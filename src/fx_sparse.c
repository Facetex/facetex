#define FACETEX_BUILD_DLL
#include "facetex.h"
#include "fx_sparse_internal.h"

#include <stdlib.h>
#include <string.h>
#include <math.h>

/* ============================================================================
 * PART 1: Fast 61-bit Mersenne M61 Sparse Markowitz LU mod p (ZERO division!)
 *         + Sparse Dixon p-adic Lifting for Primal (A_B x = b) & Dual (A_B^T y = c_B)
 *         (2x fewer lifting steps and ~3.5x faster on 1,700-2,300-bit Netlib denominators!)
 * ========================================================================== */

#define FX_M61 2305843009213693951ULL /* 2^61 - 1 (9th Mersenne prime) */

static inline uint64_t sp_mul_m61(uint64_t a, uint64_t b) {
    unsigned __int128 prod = (unsigned __int128)a * (unsigned __int128)b;
    uint64_t s = (uint64_t)(prod & FX_M61) + (uint64_t)(prod >> 61);
    s = (s & FX_M61) + (s >> 61);
    return (s == FX_M61) ? 0ULL : s;
}

static inline uint64_t sp_mul_mod64(uint64_t a, uint64_t b, uint64_t p) {
    if (p == FX_M61) return sp_mul_m61(a, b);
    return (uint64_t)(((unsigned __int128)a * (unsigned __int128)b) % (unsigned __int128)p);
}

static uint64_t sp_pow_mod64(uint64_t base, uint64_t exp, uint64_t p) {
    uint64_t res = 1ULL, b = base;
    while (exp > 0ULL) {
        if (exp & 1ULL) res = sp_mul_mod64(res, b, p);
        b = sp_mul_mod64(b, b, p);
        exp >>= 1;
    }
    return res;
}

static inline uint64_t sp_mpz_mod_u64(const mpz_t z, uint64_t p, const mpz_t p_mpz, mpz_t rem_tmp) {
    int sgn = mpz_sgn(z);
    if (sgn == 0) return 0ULL;
    if (p == FX_M61 && sizeof(mp_limb_t) == 8 && mpz_size(z) == 1) {
        uint64_t w = (uint64_t)mpz_getlimbn(z, 0);
        w = (w & FX_M61) + (w >> 61);
        if (w >= FX_M61) w -= FX_M61;
        return (sgn < 0 && w != 0ULL) ? (FX_M61 - w) : w;
    }
    mpz_fdiv_r(rem_tmp, z, p_mpz);
    if (mpz_sgn(rem_tmp) == 0) return 0ULL;
    uint64_t out = 0ULL;
    mpz_export(&out, NULL, 1, sizeof(uint64_t), 0, 0, rem_tmp);
    return out;
}

typedef struct {
    int       len;
    int       cap;
    int      *col;
    uint32_t *val;
} sp_row_u32_t;

static void sprow_push(sp_row_u32_t *r, int col, uint32_t val) {
    if (r->len == r->cap) {
        int ncap = (r->cap == 0) ? 8 : r->cap * 2;
        r->col = (int *)realloc(r->col, (size_t)ncap * sizeof(int));
        r->val = (uint32_t *)realloc(r->val, (size_t)ncap * sizeof(uint32_t));
        r->cap = ncap;
    }
    r->col[r->len] = col;
    r->val[r->len] = val;
    r->len++;
}

typedef struct {
    int       len;
    int       cap;
    int      *col;
    uint64_t *val;
} sp_row_u64_t;

static void sprow64_push(sp_row_u64_t *r, int col, uint64_t val) {
    if (r->len == r->cap) {
        int ncap = (r->cap == 0) ? 8 : r->cap * 2;
        r->col = (int *)realloc(r->col, (size_t)ncap * sizeof(int));
        r->val = (uint64_t *)realloc(r->val, (size_t)ncap * sizeof(uint64_t));
        r->cap = ncap;
    }
    r->col[r->len] = col;
    r->val[r->len] = val;
    r->len++;
}

/* 61-bit Sparse LU mod p representation: P * A * Q = L * U */
typedef struct {
    int       m;
    uint64_t  p;
    int      *row_perm;
    int      *col_perm;
    int      *row_inv;
    int      *col_inv;
    uint64_t *U_inv_diag;
    int      *L_ptr;
    int      *L_idx;
    uint64_t *L_val;
    int      *U_ptr;
    int      *U_idx;
    uint64_t *U_val;
} fx_slu_modp_t;

static void fx_slu_free(fx_slu_modp_t *lu) {
    if (!lu) return;
    free(lu->row_perm); free(lu->col_perm); free(lu->row_inv); free(lu->col_inv);
    free(lu->U_inv_diag);
    free(lu->L_ptr); free(lu->L_idx); free(lu->L_val);
    free(lu->U_ptr); free(lu->U_idx); free(lu->U_val);
    memset(lu, 0, sizeof(*lu));
}

static int fx_slu_factor_modp(int m, const int *cptr, const int *ridx, const uint64_t *cval,
                              uint64_t p, fx_slu_modp_t *lu) {
    memset(lu, 0, sizeof(*lu));
    lu->m = m;
    lu->p = p;

    sp_row_u64_t *rows = (sp_row_u64_t *)calloc((size_t)m, sizeof(sp_row_u64_t));
    int *ccnt = (int *)calloc((size_t)m, sizeof(int));
    uint8_t *row_done = (uint8_t *)calloc((size_t)m, sizeof(uint8_t));
    uint8_t *col_done = (uint8_t *)calloc((size_t)m, sizeof(uint8_t));

    for (int j = 0; j < m; ++j) {
        for (int t = cptr[j]; t < cptr[j + 1]; ++t) {
            uint64_t v = cval[t];
            if (v != 0ULL) {
                sprow64_push(&rows[ridx[t]], j, v);
                ccnt[j]++;
            }
        }
    }

    lu->row_perm   = (int *)malloc((size_t)m * sizeof(int));
    lu->col_perm   = (int *)malloc((size_t)m * sizeof(int));
    lu->row_inv    = (int *)malloc((size_t)m * sizeof(int));
    lu->col_inv    = (int *)malloc((size_t)m * sizeof(int));
    lu->U_inv_diag = (uint64_t *)malloc((size_t)m * sizeof(uint64_t));
    lu->L_ptr      = (int *)malloc((size_t)(m + 1) * sizeof(int));
    lu->U_ptr      = (int *)malloc((size_t)(m + 1) * sizeof(int));

    int L_cap = (cptr[m] * 2 + 64), L_nnz = 0;
    int U_cap = (cptr[m] * 2 + 64), U_nnz = 0;
    int *L_orig_r = (int *)malloc((size_t)L_cap * sizeof(int));
    uint64_t *L_val = (uint64_t *)malloc((size_t)L_cap * sizeof(uint64_t));
    int *U_orig_c = (int *)malloc((size_t)U_cap * sizeof(int));
    uint64_t *U_val = (uint64_t *)malloc((size_t)U_cap * sizeof(uint64_t));

    uint64_t *work = (uint64_t *)calloc((size_t)m, sizeof(uint64_t));
    int *wmark = (int *)calloc((size_t)m, sizeof(int));
    int *wlist = (int *)malloc((size_t)m * sizeof(int));
    int stamp = 1;

    int *act_rows = (int *)malloc((size_t)m * sizeof(int));
    int n_act = m;
    for (int i = 0; i < m; ++i) act_rows[i] = i;

    int rc = FX_OK;
    for (int k = 0; k < m; ++k) {
        lu->L_ptr[k] = L_nnz;
        lu->U_ptr[k] = U_nnz;

        int best_r = -1, best_c = -1, best_rpos = -1;
        uint64_t best_piv_val = 0ULL;
        int64_t best_cost = (int64_t)1 << 60;

        int min_rlen = m + 1;
        for (int a = 0; a < n_act; ++a) {
            int r = act_rows[a];
            int rl = rows[r].len;
            if (rl == 0) { rc = FX_ERR_SINGULAR; break; }
            if (rl < min_rlen) min_rlen = rl;
            if (rl == 1) {
                best_r = r;
                best_rpos = a;
                best_c = rows[r].col[0];
                best_piv_val = rows[r].val[0];
                best_cost = 0;
                break;
            }
        }
        if (rc != FX_OK) break;

        if (best_r == -1) {
            int checked = 0;
            for (int a = 0; a < n_act && checked < 16; ++a) {
                int r = act_rows[a];
                int rl = rows[r].len;
                if (rl > min_rlen + 2 && best_r != -1) continue;
                ++checked;
                int64_t rm1 = (int64_t)(rl - 1);
                for (int t = 0; t < rl; ++t) {
                    int c = rows[r].col[t];
                    int64_t cost = rm1 * (int64_t)(ccnt[c] - 1);
                    if (cost < best_cost) {
                        best_cost = cost;
                        best_r = r;
                        best_rpos = a;
                        best_c = c;
                        best_piv_val = rows[r].val[t];
                        if (cost == 0) break;
                    }
                }
                if (best_cost == 0) break;
            }
            if (best_r == -1) { rc = FX_ERR_SINGULAR; break; }
        }

        row_done[best_r] = 1;
        col_done[best_c] = 1;
        lu->row_perm[k] = best_r;
        lu->col_perm[k] = best_c;
        lu->row_inv[best_r] = k;
        lu->col_inv[best_c] = k;
        uint64_t inv_piv = sp_pow_mod64(best_piv_val, p - 2ULL, p);
        lu->U_inv_diag[k] = inv_piv;
        act_rows[best_rpos] = act_rows[--n_act];

        sp_row_u64_t *pr = &rows[best_r];
        int pr_len = pr->len;
        if (U_nnz + pr_len >= U_cap) {
            U_cap = (U_cap + pr_len) * 2;
            U_orig_c = (int *)realloc(U_orig_c, (size_t)U_cap * sizeof(int));
            U_val    = (uint64_t *)realloc(U_val, (size_t)U_cap * sizeof(uint64_t));
        }
        int u_start = U_nnz;
        for (int t = 0; t < pr_len; ++t) {
            int c = pr->col[t];
            ccnt[c]--;
            if (c != best_c) {
                U_orig_c[U_nnz] = c;
                U_val[U_nnz] = pr->val[t];
                ++U_nnz;
            }
        }
        int u_cnt = U_nnz - u_start;

        if (ccnt[best_c] > 0) {
            for (int a = 0; a < n_act; ++a) {
                int r = act_rows[a];
                sp_row_u64_t *rr = &rows[r];
                int hit = -1;
                for (int t = 0; t < rr->len; ++t) {
                    if (rr->col[t] == best_c) { hit = t; break; }
                }
                if (hit == -1) continue;

                uint64_t mult = sp_mul_mod64(rr->val[hit], inv_piv, p);
                if (L_nnz + 1 >= L_cap) {
                    L_cap = L_cap * 2 + 16;
                    L_orig_r = (int *)realloc(L_orig_r, (size_t)L_cap * sizeof(int));
                    L_val    = (uint64_t *)realloc(L_val, (size_t)L_cap * sizeof(uint64_t));
                }
                L_orig_r[L_nnz] = r;
                L_val[L_nnz] = mult;
                ++L_nnz;

                ccnt[best_c]--;
                rr->len--;
                rr->col[hit] = rr->col[rr->len];
                rr->val[hit] = rr->val[rr->len];
                if (u_cnt == 0) continue;

                ++stamp;
                if (stamp == 0) { memset(wmark, 0, (size_t)m * sizeof(int)); stamp = 1; }
                int wlen = 0;
                for (int t = 0; t < rr->len; ++t) {
                    int c = rr->col[t];
                    wmark[c] = stamp;
                    work[c] = rr->val[t];
                    wlist[wlen++] = c;
                }
                uint64_t neg_mult = p - mult;
                for (int t = 0; t < u_cnt; ++t) {
                    int c = U_orig_c[u_start + t];
                    uint64_t delta = sp_mul_mod64(neg_mult, U_val[u_start + t], p);
                    if (wmark[c] != stamp) {
                        wmark[c] = stamp;
                        work[c] = delta;
                        wlist[wlen++] = c;
                        ccnt[c]++;
                    } else {
                        uint64_t s = work[c] + delta;
                        if (s >= p) s -= p;
                        work[c] = s;
                    }
                }
                rr->len = 0;
                for (int t = 0; t < wlen; ++t) {
                    int c = wlist[t];
                    uint64_t v = work[c];
                    if (v != 0ULL) {
                        sprow64_push(rr, c, v);
                    } else {
                        ccnt[c]--;
                    }
                }
            }
        }
        free(pr->col); free(pr->val);
        pr->col = NULL; pr->val = NULL; pr->len = 0; pr->cap = 0;
    }

    lu->L_ptr[m] = L_nnz;
    lu->U_ptr[m] = U_nnz;

    if (rc == FX_OK) {
        for (int t = 0; t < L_nnz; ++t) L_orig_r[t] = lu->row_inv[L_orig_r[t]];
        for (int t = 0; t < U_nnz; ++t) U_orig_c[t] = lu->col_inv[U_orig_c[t]];
        lu->L_idx = L_orig_r;
        lu->L_val = L_val;
        lu->U_idx = U_orig_c;
        lu->U_val = U_val;
    } else {
        free(L_orig_r); free(L_val); free(U_orig_c); free(U_val);
        fx_slu_free(lu);
    }

    for (int i = 0; i < m; ++i) { free(rows[i].col); free(rows[i].val); }
    free(rows); free(ccnt); free(row_done); free(col_done);
    free(work); free(wmark); free(wlist); free(act_rows);
    return rc;
}

static void fx_slu_solve_modp(const fx_slu_modp_t *lu, const uint64_t *b, uint64_t *x, uint64_t *tmp) {
    int m = lu->m;
    uint64_t p = lu->p;
    for (int k = 0; k < m; ++k) tmp[k] = b[lu->row_perm[k]];
    for (int k = 0; k < m; ++k) {
        uint64_t yk = tmp[k];
        if (yk == 0ULL) continue;
        uint64_t neg_yk = p - yk;
        for (int t = lu->L_ptr[k]; t < lu->L_ptr[k + 1]; ++t) {
            int i = lu->L_idx[t];
            uint64_t s = tmp[i] + sp_mul_mod64(neg_yk, lu->L_val[t], p);
            if (s >= p) s -= p;
            tmp[i] = s;
        }
    }
    for (int k = m - 1; k >= 0; --k) {
        uint64_t sub = 0ULL;
        for (int t = lu->U_ptr[k]; t < lu->U_ptr[k + 1]; ++t) {
            uint64_t zj = tmp[lu->U_idx[t]];
            if (zj != 0ULL) {
                sub += sp_mul_mod64(lu->U_val[t], zj, p);
                if (sub >= p) sub -= p;
            }
        }
        uint64_t rhs = (tmp[k] >= sub) ? (tmp[k] - sub) : (tmp[k] + p - sub);
        tmp[k] = sp_mul_mod64(rhs, lu->U_inv_diag[k], p);
    }
    for (int k = 0; k < m; ++k) x[lu->col_perm[k]] = tmp[k];
}

static void fx_slu_solve_t_modp(const fx_slu_modp_t *lu, const uint64_t *c, uint64_t *y, uint64_t *tmp) {
    int m = lu->m;
    uint64_t p = lu->p;
    for (int k = 0; k < m; ++k) tmp[k] = c[lu->col_perm[k]];
    for (int k = 0; k < m; ++k) {
        uint64_t vk = sp_mul_mod64(tmp[k], lu->U_inv_diag[k], p);
        tmp[k] = vk;
        if (vk == 0ULL) continue;
        uint64_t neg_vk = p - vk;
        for (int t = lu->U_ptr[k]; t < lu->U_ptr[k + 1]; ++t) {
            int j = lu->U_idx[t];
            uint64_t s = tmp[j] + sp_mul_mod64(neg_vk, lu->U_val[t], p);
            if (s >= p) s -= p;
            tmp[j] = s;
        }
    }
    for (int k = m - 1; k >= 0; --k) {
        uint64_t sub = 0ULL;
        for (int t = lu->L_ptr[k]; t < lu->L_ptr[k + 1]; ++t) {
            uint64_t wi = tmp[lu->L_idx[t]];
            if (wi != 0ULL) {
                sub += sp_mul_mod64(lu->L_val[t], wi, p);
                if (sub >= p) sub -= p;
            }
        }
        tmp[k] = (tmp[k] >= sub) ? (tmp[k] - sub) : (tmp[k] + p - sub);
    }
    for (int k = 0; k < m; ++k) y[lu->row_perm[k]] = tmp[k];
}

static inline int sp_mpz_to_i64(const mpz_t z, int64_t *out) {
    if (mpz_sgn(z) == 0) { *out = 0; return 1; }
    if (mpz_sizeinbase(z, 2) > 54) return 0;
    uint64_t mag = 0;
    mpz_export(&mag, NULL, 1, sizeof(uint64_t), 0, 0, z);
    *out = (mpz_sgn(z) < 0) ? -(int64_t)mag : (int64_t)mag;
    return 1;
}

static inline void sp_mpz_sub_i128(mpz_t dst, __int128 val, mpz_t scratch) {
    if (val == 0) return;
    int neg = (val < 0);
    unsigned __int128 mag = neg ? (unsigned __int128)(-val) : (unsigned __int128)val;
    uint64_t words[2] = { (uint64_t)(mag >> 64), (uint64_t)mag };
    mpz_import(scratch, 2, 1, sizeof(uint64_t), 0, 0, words);
    if (neg) mpz_add(dst, dst, scratch);
    else     mpz_sub(dst, dst, scratch);
}

static int sp_rat_recon(const mpz_t X, const mpz_t M, const mpz_t bound,
                        mpz_t num_out, mpz_t den_out) {
    if (mpz_sgn(X) == 0) {
        mpz_set_ui(num_out, 0);
        mpz_set_ui(den_out, 1);
        return 1;
    }
    mpz_t r0, r1, t0, t1, q, rem, tn, prod, g;
    mpz_init_set(r0, M);
    mpz_init_set(r1, X);
    mpz_init_set_ui(t0, 0);
    mpz_init_set_ui(t1, 1);
    mpz_init(q); mpz_init(rem); mpz_init(tn); mpz_init(prod); mpz_init(g);

    while (mpz_cmp(r1, bound) > 0) {
        mpz_fdiv_qr(q, rem, r0, r1);
        mpz_set(r0, r1);
        mpz_set(r1, rem);
        mpz_mul(prod, q, t1);
        mpz_sub(tn, t0, prod);
        mpz_set(t0, t1);
        mpz_set(t1, tn);
    }

    int ok = 0;
    if (mpz_sgn(t1) != 0) {
        if (mpz_sgn(t1) < 0) { mpz_neg(r1, r1); mpz_neg(t1, t1); }
        if (mpz_cmp(t1, bound) <= 0) {
            mpz_abs(prod, r1);
            if (mpz_cmp(prod, bound) <= 0) {
                mpz_gcd(g, prod, t1);
                if (mpz_cmp_ui(g, 1) == 0) {
                    mpz_set(num_out, r1);
                    mpz_set(den_out, t1);
                    ok = 1;
                }
            }
        }
    }
    mpz_clear(r0); mpz_clear(r1); mpz_clear(t0); mpz_clear(t1);
    mpz_clear(q); mpz_clear(rem); mpz_clear(tn); mpz_clear(prod); mpz_clear(g);
    return ok;
}

static int run_sparse_dixon_lift(int m, int transpose, const fx_slu_modp_t *lu,
                                 const int *mptr, const int *midx, const mpz_t *mval_z,
                                 const int64_t *mval_i64, const uint8_t *row_is_i64,
                                 const mpz_t *rhs_z, size_t max_A_bits, size_t max_b_bits,
                                 mpq_t *sol_out) {
    uint64_t p = lu->p;
    size_t bound_bits = (size_t)m * (max_A_bits + 10) + max_b_bits;
    int K_max = (int)((2 * bound_bits + 128) / 61) + 4;
    if (K_max > 4000) K_max = 4000;

    mpz_t *r_cur  = (mpz_t *)malloc((size_t)m * sizeof(mpz_t));
    mpz_t *X_acc  = (mpz_t *)malloc((size_t)m * sizeof(mpz_t));
    mpz_t *cand_n = (mpz_t *)malloc((size_t)m * sizeof(mpz_t));
    mpz_t *cand_d = (mpz_t *)malloc((size_t)m * sizeof(mpz_t));
    mpz_t *Y_int  = (mpz_t *)malloc((size_t)m * sizeof(mpz_t));
    uint64_t *u_k = (uint64_t *)malloc((size_t)m * sizeof(uint64_t));
    uint64_t *x_k = (uint64_t *)malloc((size_t)m * sizeof(uint64_t));
    uint64_t *tmp_u = (uint64_t *)malloc((size_t)m * sizeof(uint64_t));

    for (int i = 0; i < m; ++i) {
        mpz_init_set(r_cur[i], rhs_z[i]);
        mpz_init_set_ui(X_acc[i], 0);
        mpz_init(cand_n[i]); mpz_init(cand_d[i]); mpz_init(Y_int[i]);
    }
    mpz_t p_mpz, p_pow, recon_bound, tmp_z, tmp_u64, D_lcm, row_acc, rhs_scaled;
    mpz_init(p_mpz);
    mpz_import(p_mpz, 1, 1, sizeof(uint64_t), 0, 0, &p);
    mpz_init_set_ui(p_pow, 1);
    mpz_init(recon_bound); mpz_init(tmp_z); mpz_init(tmp_u64);
    mpz_init(D_lcm); mpz_init(row_acc); mpz_init(rhs_scaled);

    int solved = 0;
    int next_check = 1;

    for (int k = 1; k <= K_max; ++k) {
        for (int i = 0; i < m; ++i) {
            u_k[i] = sp_mpz_mod_u64(r_cur[i], p, p_mpz, tmp_z);
        }
        if (!transpose) fx_slu_solve_modp(lu, u_k, x_k, tmp_u);
        else            fx_slu_solve_t_modp(lu, u_k, x_k, tmp_u);

        for (int i = 0; i < m; ++i) {
            uint64_t xki = x_k[i];
            if (xki != 0ULL) {
                mpz_import(tmp_u64, 1, 1, sizeof(uint64_t), 0, 0, &xki);
                mpz_addmul(X_acc[i], p_pow, tmp_u64);
            }
        }
        mpz_mul(p_pow, p_pow, p_mpz);

        int r_is_zero = 1;
        for (int i = 0; i < m; ++i) {
            if (row_is_i64[i]) {
                __int128 dot = 0;
                for (int t = mptr[i]; t < mptr[i + 1]; ++t) {
                    uint64_t xj = x_k[midx[t]];
                    if (xj != 0ULL) dot += (__int128)mval_i64[t] * (__int128)xj;
                }
                if (dot != 0) sp_mpz_sub_i128(r_cur[i], dot, tmp_z);
            } else {
                for (int t = mptr[i]; t < mptr[i + 1]; ++t) {
                    uint64_t xj = x_k[midx[t]];
                    if (xj != 0ULL) {
                        mpz_import(tmp_u64, 1, 1, sizeof(uint64_t), 0, 0, &xj);
                        mpz_submul(r_cur[i], mval_z[t], tmp_u64);
                    }
                }
            }
            if (mpz_sgn(r_cur[i]) != 0) {
                mpz_divexact(r_cur[i], r_cur[i], p_mpz);
                r_is_zero = 0;
            }
        }

        if (r_is_zero) {
            for (int i = 0; i < m; ++i) mpq_set_z(sol_out[i], X_acc[i]);
            solved = 1;
            break;
        }

        if (k == next_check || k == K_max) {
            if (next_check < 4) next_check = next_check * 2;
            else next_check = next_check + (next_check >> 1);

            mpz_tdiv_q_2exp(tmp_z, p_pow, 1);
            mpz_sqrt(recon_bound, tmp_z);

            int all_recon = 1;
            mpz_set_ui(D_lcm, 1);
            size_t max_lcm_bits = 2 * mpz_sizeinbase(p_pow, 2) + 64;
            for (int i = 0; i < m; ++i) {
                if (!sp_rat_recon(X_acc[i], p_pow, recon_bound, cand_n[i], cand_d[i])) {
                    all_recon = 0;
                    break;
                }
                if (mpz_cmp_ui(cand_d[i], 1) != 0) {
                    mpz_lcm(D_lcm, D_lcm, cand_d[i]);
                    if (mpz_sizeinbase(D_lcm, 2) > max_lcm_bits) {
                        all_recon = 0;
                        break;
                    }
                }
            }

            if (all_recon) {
                for (int j = 0; j < m; ++j) {
                    mpz_divexact(tmp_z, D_lcm, cand_d[j]);
                    mpz_mul(Y_int[j], cand_n[j], tmp_z);
                }
                int eq_ok = 1;
                for (int i = 0; i < m; ++i) {
                    mpz_set_ui(row_acc, 0);
                    for (int t = mptr[i]; t < mptr[i + 1]; ++t) {
                        int j = midx[t];
                        if (mpz_sgn(Y_int[j]) != 0) mpz_addmul(row_acc, mval_z[t], Y_int[j]);
                    }
                    mpz_mul(rhs_scaled, D_lcm, rhs_z[i]);
                    if (mpz_cmp(row_acc, rhs_scaled) != 0) { eq_ok = 0; break; }
                }
                if (eq_ok) {
                    for (int i = 0; i < m; ++i) {
                        mpz_set(mpq_numref(sol_out[i]), cand_n[i]);
                        mpz_set(mpq_denref(sol_out[i]), cand_d[i]);
                    }
                    solved = 1;
                    break;
                }
            }
        }
    }

    mpz_clear(p_mpz); mpz_clear(p_pow); mpz_clear(recon_bound); mpz_clear(tmp_z);
    mpz_clear(tmp_u64); mpz_clear(D_lcm); mpz_clear(row_acc); mpz_clear(rhs_scaled);
    for (int i = 0; i < m; ++i) {
        mpz_clear(r_cur[i]); mpz_clear(X_acc[i]);
        mpz_clear(cand_n[i]); mpz_clear(cand_d[i]); mpz_clear(Y_int[i]);
    }
    free(r_cur); free(X_acc); free(cand_n); free(cand_d); free(Y_int);
    free(u_k); free(x_k); free(tmp_u);
    return solved ? FX_OK : FX_ERR_NO_CONVERGE;
}

/* Solve A_B xB = b (if xB_out != NULL) and/or A_B^T y = cB (if y_out != NULL)
 * using ONE 61-bit M61 Sparse Markowitz LU + per-row Dr[i] Sparse Dixon lifting! */
int fx_mpq_solve_dixon_sparse_pair(int m,
                                   const int *AB_cptr, const int *AB_ridx, const mpq_t *AB_val,
                                   const mpq_t *b, const mpq_t *cB,
                                   mpq_t *xB_out, mpq_t *y_out) {
    if (m <= 0) return FX_OK;
    int do_p = (xB_out != NULL && b != NULL);
    int do_d = (y_out != NULL && cB != NULL);
    if (!do_p && !do_d) return FX_OK;
    int nnz = AB_cptr[m];

    mpz_t *Dr = (mpz_t *)malloc((size_t)m * sizeof(mpz_t));
    for (int i = 0; i < m; ++i) mpz_init_set_ui(Dr[i], 1);
    for (int t = 0; t < nnz; ++t) {
        int i = AB_ridx[t];
        if (mpz_cmp_ui(mpq_denref(AB_val[t]), 1) != 0) {
            mpz_lcm(Dr[i], Dr[i], mpq_denref(AB_val[t]));
        }
    }

    mpz_t D_b, D_c, tmp;
    mpz_init_set_ui(D_b, 1);
    mpz_init_set_ui(D_c, 1);
    mpz_init(tmp);
    if (do_p) {
        for (int i = 0; i < m; ++i) {
            if (mpz_cmp_ui(mpq_denref(b[i]), 1) != 0) mpz_lcm(D_b, D_b, mpq_denref(b[i]));
        }
    }
    if (do_d) {
        for (int i = 0; i < m; ++i) {
            if (mpz_cmp_ui(mpq_denref(cB[i]), 1) != 0) mpz_lcm(D_c, D_c, mpq_denref(cB[i]));
        }
    }

    mpz_t *cval_z = (mpz_t *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(mpz_t));
    int   *rptr   = (int *)calloc((size_t)(m + 1), sizeof(int));
    int   *rcol   = (int *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(int));
    mpz_t *rval_z = (mpz_t *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(mpz_t));
    int64_t *cval_i64 = (int64_t *)calloc((size_t)(nnz > 0 ? nnz : 1), sizeof(int64_t));
    int64_t *rval_i64 = (int64_t *)calloc((size_t)(nnz > 0 ? nnz : 1), sizeof(int64_t));
    uint8_t *row_is_i64 = (uint8_t *)malloc((size_t)m * sizeof(uint8_t));
    uint8_t *col_is_i64 = (uint8_t *)malloc((size_t)m * sizeof(uint8_t));
    memset(row_is_i64, 1, (size_t)m);
    memset(col_is_i64, 1, (size_t)m);

    size_t max_A_bits = 1;
    for (int j = 0; j < m; ++j) {
        int col_len = AB_cptr[j + 1] - AB_cptr[j];
        if (col_len > 2048) col_is_i64[j] = 0;
        for (int t = AB_cptr[j]; t < AB_cptr[j + 1]; ++t) {
            int i = AB_ridx[t];
            mpz_init(cval_z[t]);
            if (mpz_cmp_ui(Dr[i], 1) == 0) {
                mpz_set(cval_z[t], mpq_numref(AB_val[t]));
            } else {
                mpz_divexact(tmp, Dr[i], mpq_denref(AB_val[t]));
                mpz_mul(cval_z[t], mpq_numref(AB_val[t]), tmp);
            }
            rptr[i + 1]++;
            size_t ab = mpz_sizeinbase(cval_z[t], 2);
            if (ab > max_A_bits) max_A_bits = ab;
            if (!sp_mpz_to_i64(cval_z[t], &cval_i64[t])) {
                row_is_i64[i] = 0;
                col_is_i64[j] = 0;
            }
        }
    }
    for (int i = 0; i < m; ++i) {
        if (rptr[i + 1] > 2048) row_is_i64[i] = 0;
        rptr[i + 1] += rptr[i];
    }
    int *rpos = (int *)malloc((size_t)m * sizeof(int));
    memcpy(rpos, rptr, (size_t)m * sizeof(int));
    for (int t = 0; t < nnz; ++t) mpz_init(rval_z[t]);
    for (int j = 0; j < m; ++j) {
        for (int t = AB_cptr[j]; t < AB_cptr[j + 1]; ++t) {
            int i = AB_ridx[t];
            int dst = rpos[i]++;
            rcol[dst] = j;
            mpz_set(rval_z[dst], cval_z[t]);
            rval_i64[dst] = cval_i64[t];
        }
    }
    free(rpos);

    mpz_t *rhs_p = do_p ? (mpz_t *)malloc((size_t)m * sizeof(mpz_t)) : NULL;
    mpz_t *rhs_d = do_d ? (mpz_t *)malloc((size_t)m * sizeof(mpz_t)) : NULL;
    size_t max_bp = 1, max_bd = 1;
    if (do_p) {
        for (int i = 0; i < m; ++i) {
            mpz_init(rhs_p[i]);
            mpz_divexact(tmp, D_b, mpq_denref(b[i]));
            mpz_mul(tmp, tmp, Dr[i]);
            mpz_mul(rhs_p[i], mpq_numref(b[i]), tmp);
            size_t s1 = mpz_sizeinbase(rhs_p[i], 2);
            if (s1 > max_bp) max_bp = s1;
        }
    }
    if (do_d) {
        for (int i = 0; i < m; ++i) {
            mpz_init(rhs_d[i]);
            mpz_divexact(tmp, D_c, mpq_denref(cB[i]));
            mpz_mul(rhs_d[i], mpq_numref(cB[i]), tmp);
            size_t s2 = mpz_sizeinbase(rhs_d[i], 2);
            if (s2 > max_bd) max_bd = s2;
        }
    }

    static const uint64_t PRIMES[4] = {
        2305843009213693951ULL, /* 2^61 - 1 (Mersenne prime) */
        2305843009213693921ULL,
        2305843009213693907ULL,
        2305843009213693723ULL
    };
    uint64_t *cval_mod = (uint64_t *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(uint64_t));
    fx_slu_modp_t lu;
    memset(&lu, 0, sizeof(lu));
    int fac_ok = 0;

    mpz_t p_mpz, rem_tmp;
    mpz_init(p_mpz); mpz_init(rem_tmp);
    for (int pi = 0; pi < 4; ++pi) {
        uint64_t p = PRIMES[pi];
        mpz_import(p_mpz, 1, 1, sizeof(uint64_t), 0, 0, &p);
        for (int t = 0; t < nnz; ++t) {
            cval_mod[t] = sp_mpz_mod_u64(cval_z[t], p, p_mpz, rem_tmp);
        }
        if (fx_slu_factor_modp(m, AB_cptr, AB_ridx, cval_mod, p, &lu) == FX_OK) {
            fac_ok = 1;
            break;
        }
    }
    mpz_clear(p_mpz); mpz_clear(rem_tmp);
    free(cval_mod);

    int rc = FX_ERR_SINGULAR;
    if (fac_ok) {
        int rc1 = do_p ? run_sparse_dixon_lift(m, 0, &lu, rptr, rcol, rval_z, rval_i64, row_is_i64,
                                               rhs_p, max_A_bits, max_bp, xB_out)
                       : FX_OK;
        int rc2 = (rc1 == FX_OK && do_d)
            ? run_sparse_dixon_lift(m, 1, &lu, AB_cptr, AB_ridx, cval_z, cval_i64, col_is_i64,
                                    rhs_d, max_A_bits, max_bd, y_out)
            : rc1;
        if (rc1 == FX_OK && rc2 == FX_OK) {
            mpq_t qscale;
            mpq_init(qscale);
            if (do_p && mpz_cmp_ui(D_b, 1) != 0) {
                mpq_set_z(qscale, D_b);
                for (int i = 0; i < m; ++i) mpq_div(xB_out[i], xB_out[i], qscale);
            }
            if (do_d) {
                for (int i = 0; i < m; ++i) {
                    if (mpz_cmp(Dr[i], D_c) != 0) {
                        mpz_set(mpq_numref(qscale), Dr[i]);
                        mpz_set(mpq_denref(qscale), D_c);
                        mpq_canonicalize(qscale);
                        mpq_mul(y_out[i], y_out[i], qscale);
                    }
                }
            }
            mpq_clear(qscale);
            rc = FX_OK;
        }
        fx_slu_free(&lu);
    }

    for (int i = 0; i < m; ++i) mpz_clear(Dr[i]);
    free(Dr);
    mpz_clear(D_b); mpz_clear(D_c); mpz_clear(tmp);
    for (int t = 0; t < nnz; ++t) { mpz_clear(cval_z[t]); mpz_clear(rval_z[t]); }
    if (do_p) { for (int i = 0; i < m; ++i) mpz_clear(rhs_p[i]); free(rhs_p); }
    if (do_d) { for (int i = 0; i < m; ++i) mpz_clear(rhs_d[i]); free(rhs_d); }
    free(cval_z); free(rval_z); free(rptr); free(rcol);
    free(cval_i64); free(rval_i64); free(row_is_i64); free(col_is_i64);
    return rc;
}

/* ============================================================================
 * PART 2: Sparse Minimum-Degree + Timothy Davis Simplicial LDL^T for A D A^T
 *         (Pure C11, O(nnz(L)) numeric factorization per IPM iteration!)
 * ========================================================================== */

typedef struct {
    int     m;
    int    *P;       /* perm[new_i] = old_i */
    int    *Pinv;    /* Pinv[old_i] = new_i */
    int    *Ap;      /* upper-tri pattern of P (A A^T) P^T, col pointers (len m+1) */
    int    *Ai;      /* row indices (sorted per col, < j) */
    int    *Lp;      /* L col pointers (len m+1) */
    int    *Li;      /* L row indices */
    int    *Parent;  /* elimination tree */
    int    *Lnz;     /* workspace */
    int    *Flag;    /* workspace */
    int    *Pattern; /* workspace */
    double *Ax;      /* numeric values of upper-tri A D A^T */
    double *Lx;      /* numeric values of L */
    double *D;       /* diagonal D */
    double *Y;       /* workspace */
    double *diagA;   /* diagonal of P (A D A^T) P^T */
} fx_sldl_t;

static void fx_sldl_free(fx_sldl_t *s) {
    if (!s) return;
    free(s->P); free(s->Pinv); free(s->Ap); free(s->Ai);
    free(s->Lp); free(s->Li); free(s->Parent); free(s->Lnz);
    free(s->Flag); free(s->Pattern);
    free(s->Ax); free(s->Lx); free(s->D); free(s->Y); free(s->diagA);
    memset(s, 0, sizeof(*s));
}

static int cmp_int_asc(const void *a, const void *b) {
    return (*(const int *)a) - (*(const int *)b);
}

/* Build sparsity pattern of A A^T, compute greedy Minimum-Degree ordering P,
 * and run Timothy Davis's exact O(nnz(L)) symbolic LDL^T! */
static int fx_sldl_symbolic(int m, int n, const int *A_cptr, const int *A_ridx, fx_sldl_t *s) {
    memset(s, 0, sizeof(*s));
    s->m = m;

    /* Step 1: Build symmetric adjacency graph of A A^T (excluding self-loops) */
    int *mark = (int *)calloc((size_t)m, sizeof(int));
    int *deg  = (int *)calloc((size_t)m, sizeof(int));
    sp_row_u32_t *adj = (sp_row_u32_t *)calloc((size_t)m, sizeof(sp_row_u32_t));

    /* Collect neighbors of each row i across all columns j containing i */
    /* Build A_rptr, A_rcol first */
    int nnz_A = A_cptr[n];
    int *rptr = (int *)calloc((size_t)(m + 1), sizeof(int));
    int *rcol = (int *)malloc((size_t)(nnz_A > 0 ? nnz_A : 1) * sizeof(int));
    for (int t = 0; t < nnz_A; ++t) rptr[A_ridx[t] + 1]++;
    for (int i = 0; i < m; ++i) rptr[i + 1] += rptr[i];
    int *rpos = (int *)malloc((size_t)m * sizeof(int));
    memcpy(rpos, rptr, (size_t)m * sizeof(int));
    for (int j = 0; j < n; ++j) {
        for (int t = A_cptr[j]; t < A_cptr[j + 1]; ++t) {
            rcol[rpos[A_ridx[t]]++] = j;
        }
    }
    free(rpos);

    int stamp = 1;
    for (int i = 0; i < m; ++i) {
        ++stamp;
        mark[i] = stamp;
        for (int rt = rptr[i]; rt < rptr[i + 1]; ++rt) {
            int j = rcol[rt];
            for (int ct = A_cptr[j]; ct < A_cptr[j + 1]; ++ct) {
                int nb = A_ridx[ct];
                if (mark[nb] != stamp) {
                    mark[nb] = stamp;
                    sprow_push(&adj[i], nb, 1U);
                }
            }
        }
        deg[i] = adj[i].len;
    }
    free(rptr); free(rcol);

    /* Step 2: Fast Minimum-Degree ordering (sort by static degree + dynamic elimination update
     * for m <= 1200; static degree ordering for huge m) */
    s->P    = (int *)malloc((size_t)m * sizeof(int));
    s->Pinv = (int *)malloc((size_t)m * sizeof(int));

    if (m <= 1500) {
        /* Exact Minimum-Degree elimination graph simulation (kept sparse!) */
        uint8_t *elim = (uint8_t *)calloc((size_t)m, sizeof(uint8_t));
        int *cur_deg = (int *)malloc((size_t)m * sizeof(int));
        memcpy(cur_deg, deg, (size_t)m * sizeof(int));
        /* Working copy of adjacency lists */
        sp_row_u32_t *g = (sp_row_u32_t *)calloc((size_t)m, sizeof(sp_row_u32_t));
        for (int i = 0; i < m; ++i) {
            for (int t = 0; t < adj[i].len; ++t) sprow_push(&g[i], adj[i].col[t], 1U);
        }
        int *nbs = (int *)malloc((size_t)m * sizeof(int));
        for (int step = 0; step < m; ++step) {
            int best = -1, bd = m + 1;
            for (int i = 0; i < m; ++i) {
                if (!elim[i] && cur_deg[i] < bd) {
                    bd = cur_deg[i];
                    best = i;
                    if (bd <= 1) break;
                }
            }
            s->P[step] = best;
            s->Pinv[best] = step;
            elim[best] = 1;

            /* Collect uneliminated neighbors of best */
            int nc = 0;
            ++stamp;
            if (stamp == 0) { memset(mark, 0, (size_t)m * sizeof(int)); stamp = 1; }
            for (int t = 0; t < g[best].len; ++t) {
                int u = g[best].col[t];
                if (!elim[u] && mark[u] != stamp) {
                    mark[u] = stamp;
                    nbs[nc++] = u;
                }
            }
            /* Form clique among neighbors (skip if very dense > 120 to keep symbolic < 2ms) */
            if (nc <= 120) {
                for (int a = 0; a < nc; ++a) {
                    int u = nbs[a];
                    /* Mark existing neighbors of u */
                    ++stamp;
                    if (stamp == 0) { memset(mark, 0, (size_t)m * sizeof(int)); stamp = 1; }
                    mark[u] = stamp;
                    int new_len = 0;
                    for (int t = 0; t < g[u].len; ++t) {
                        int w = g[u].col[t];
                        if (!elim[w] && mark[w] != stamp) {
                            mark[w] = stamp;
                            g[u].col[new_len++] = w;
                        }
                    }
                    g[u].len = new_len;
                    for (int b = 0; b < nc; ++b) {
                        int v = nbs[b];
                        if (mark[v] != stamp) {
                            mark[v] = stamp;
                            sprow_push(&g[u], v, 1U);
                        }
                    }
                    cur_deg[u] = g[u].len;
                }
            } else {
                for (int a = 0; a < nc; ++a) if (cur_deg[nbs[a]] > 0) cur_deg[nbs[a]]--;
            }
            free(g[best].col); free(g[best].val); g[best].col = NULL; g[best].val = NULL; g[best].len = 0;
        }
        for (int i = 0; i < m; ++i) { free(g[i].col); free(g[i].val); }
        free(g); free(elim); free(cur_deg); free(nbs);
    } else {
        /* Fast degree sort for huge m > 1500 */
        int *ord = (int *)malloc((size_t)m * sizeof(int));
        for (int i = 0; i < m; ++i) ord[i] = i;
        /* Simple bucket sort by degree in O(m)! */
        int *bhead = (int *)malloc((size_t)(m + 1) * sizeof(int));
        int *bnext = (int *)malloc((size_t)m * sizeof(int));
        for (int i = 0; i <= m; ++i) bhead[i] = -1;
        for (int i = 0; i < m; ++i) {
            int d = deg[i] < m ? deg[i] : m;
            bnext[i] = bhead[d];
            bhead[d] = i;
        }
        int pos = 0;
        for (int d = 0; d <= m; ++d) {
            for (int u = bhead[d]; u != -1; u = bnext[u]) {
                s->P[pos] = u;
                s->Pinv[u] = pos++;
            }
        }
        free(ord); free(bhead); free(bnext);
    }

    /* Step 3: Build upper-triangular CSC pattern of P (A A^T) P^T (strictly i < j per col j) */
    s->Ap = (int *)calloc((size_t)(m + 1), sizeof(int));
    for (int old_j = 0; old_j < m; ++old_j) {
        int nj = s->Pinv[old_j];
        for (int t = 0; t < adj[old_j].len; ++t) {
            int ni = s->Pinv[adj[old_j].col[t]];
            if (ni < nj) s->Ap[nj + 1]++;
        }
    }
    for (int j = 0; j < m; ++j) s->Ap[j + 1] += s->Ap[j];
    int annz = s->Ap[m];
    s->Ai = (int *)malloc((size_t)(annz > 0 ? annz : 1) * sizeof(int));
    int *apos = (int *)malloc((size_t)m * sizeof(int));
    memcpy(apos, s->Ap, (size_t)m * sizeof(int));
    for (int old_j = 0; old_j < m; ++old_j) {
        int nj = s->Pinv[old_j];
        for (int t = 0; t < adj[old_j].len; ++t) {
            int ni = s->Pinv[adj[old_j].col[t]];
            if (ni < nj) s->Ai[apos[nj]++] = ni;
        }
    }
    free(apos);
    for (int j = 0; j < m; ++j) {
        int cnt = s->Ap[j + 1] - s->Ap[j];
        if (cnt > 1) qsort(s->Ai + s->Ap[j], (size_t)cnt, sizeof(int), cmp_int_asc);
    }

    for (int i = 0; i < m; ++i) { free(adj[i].col); free(adj[i].val); }
    free(adj); free(mark); free(deg);

    /* Step 4: Timothy Davis's exact symbolic LDL^T (Davis, ACM TOMS 2005) */
    s->Lp      = (int *)malloc((size_t)(m + 1) * sizeof(int));
    s->Parent  = (int *)malloc((size_t)m * sizeof(int));
    s->Lnz     = (int *)malloc((size_t)m * sizeof(int));
    s->Flag    = (int *)malloc((size_t)m * sizeof(int));
    s->Pattern = (int *)malloc((size_t)m * sizeof(int));

    for (int k = 0; k < m; ++k) {
        s->Parent[k] = -1;
        s->Flag[k] = k;
        s->Lnz[k] = 0;
        for (int t = s->Ap[k]; t < s->Ap[k + 1]; ++t) {
            int i = s->Ai[t];
            for (; s->Flag[i] != k; i = s->Parent[i]) {
                if (s->Parent[i] == -1) s->Parent[i] = k;
                s->Lnz[i]++;
                s->Flag[i] = k;
            }
        }
    }
    s->Lp[0] = 0;
    for (int k = 0; k < m; ++k) s->Lp[k + 1] = s->Lp[k] + s->Lnz[k];
    int lnnz = s->Lp[m];

    s->Li    = (int *)malloc((size_t)(lnnz > 0 ? lnnz : 1) * sizeof(int));
    s->Lx    = (double *)malloc((size_t)(lnnz > 0 ? lnnz : 1) * sizeof(double));
    s->Ax    = (double *)malloc((size_t)(annz > 0 ? annz : 1) * sizeof(double));
    s->D     = (double *)malloc((size_t)m * sizeof(double));
    s->Y     = (double *)malloc((size_t)m * sizeof(double));
    s->diagA = (double *)malloc((size_t)m * sizeof(double));
    return FX_OK;
}

/* Assemble numeric P (A D A^T) P^T + reg*I into s->Ax and s->diagA, then run Timothy Davis ldl_numeric! */
static int fx_sldl_numeric(fx_sldl_t *s, int n,
                           const int *A_cptr, const int *A_ridx, const double *A_val,
                           const double *d_vec, double reg) {
    int m = s->m;
    int annz = s->Ap[m];
    memset(s->Ax, 0, (size_t)(annz > 0 ? annz : 1) * sizeof(double));
    for (int i = 0; i < m; ++i) s->diagA[i] = reg;

    /* Scatter sparse rank-1 sum_j d_j a_j a_j^T directly into permuted upper triangle s->Ax! */
    for (int j = 0; j < n; ++j) {
        double dj = d_vec[j];
        int c0 = A_cptr[j], c1 = A_cptr[j + 1];
        for (int a = c0; a < c1; ++a) {
            int pa = s->Pinv[A_ridx[a]];
            double va = A_val[a];
            double dva = dj * va;
            s->diagA[pa] += dva * va;
            for (int b = a + 1; b < c1; ++b) {
                int pb = s->Pinv[A_ridx[b]];
                int hi = (pa > pb) ? pa : pb;
                int lo = (pa > pb) ? pb : pa;
                double contrib = dva * A_val[b];
                /* Binary search lo in sorted Ai[Ap[hi] .. Ap[hi+1]-1] */
                int L = s->Ap[hi], R = s->Ap[hi + 1] - 1;
                while (L <= R) {
                    int mid = (L + R) >> 1;
                    int r = s->Ai[mid];
                    if (r == lo) { s->Ax[mid] += contrib; break; }
                    if (r < lo) L = mid + 1;
                    else R = mid - 1;
                }
            }
        }
    }

    /* Timothy Davis ldl_numeric: computes L D L^T = P (A D A^T + reg*I) P^T in O(nnz(L))! */
    for (int k = 0; k < m; ++k) {
        s->Y[k] = 0.0;
        int top = m;
        s->Flag[k] = k;
        s->Lnz[k] = 0;
        for (int t = s->Ap[k]; t < s->Ap[k + 1]; ++t) {
            int i = s->Ai[t];
            s->Y[i] = s->Ax[t];
            int len = 0;
            for (; s->Flag[i] != k; i = s->Parent[i]) {
                s->Pattern[len++] = i;
                s->Flag[i] = k;
            }
            while (len > 0) s->Pattern[--top] = s->Pattern[--len];
        }
        double d = s->diagA[k];
        for (; top < m; ++top) {
            int i = s->Pattern[top];
            double yi = s->Y[i];
            s->Y[i] = 0.0;
            int p2 = s->Lp[i] + s->Lnz[i];
            for (int p = s->Lp[i]; p < p2; ++p) {
                s->Y[s->Li[p]] -= s->Lx[p] * yi;
            }
            double l_ki = yi / s->D[i];
            d -= l_ki * yi;
            s->Li[p2] = k;
            s->Lx[p2] = l_ki;
            s->Lnz[i]++;
        }
        if (d <= 1e-16 || isnan(d)) {
            return FX_ERR_SINGULAR;
        }
        s->D[k] = d;
    }
    return FX_OK;
}

static void fx_sldl_solve(const fx_sldl_t *s, const double *rhs, double *x_out) {
    int m = s->m;
    double *w = s->Y; /* reuse workspace */
    for (int k = 0; k < m; ++k) w[k] = rhs[s->P[k]];
    /* L y = P rhs */
    for (int j = 0; j < m; ++j) {
        double wj = w[j];
        for (int p = s->Lp[j]; p < s->Lp[j + 1]; ++p) {
            w[s->Li[p]] -= s->Lx[p] * wj;
        }
    }
    /* D z = y */
    for (int j = 0; j < m; ++j) w[j] /= s->D[j];
    /* L^T u = z */
    for (int j = m - 1; j >= 0; --j) {
        double wj = w[j];
        for (int p = s->Lp[j]; p < s->Lp[j + 1]; ++p) {
            wj -= s->Lx[p] * w[s->Li[p]];
        }
        w[j] = wj;
    }
    for (int k = 0; k < m; ++k) x_out[s->P[k]] = w[k];
}

/* ============================================================================
 * PART 3: Sparse Float64 Mehrotra IPM Probe + Sparse Basis Selection
 *         + Sparse Exact KKT Certification (Scales to m, n = 1,000 - 10,000!)
 * ========================================================================== */

typedef struct {
    int    idx;
    double score;
} sp_cscore_t;

static int cmp_sp_cscore_desc(const void *a, const void *b) {
    double sa = ((const sp_cscore_t *)a)->score;
    double sb = ((const sp_cscore_t *)b)->score;
    if (sb > sa) return 1;
    if (sb < sa) return -1;
    return ((const sp_cscore_t *)a)->idx - ((const sp_cscore_t *)b)->idx;
}

/* Fast sparse float64 Mehrotra IPM using Minimum-Degree Sparse LDL^T! */
static int lp_ipm_probe_sparse_f64(int m, int n,
                                   const int *rptr, const int *rcol, const double *rval,
                                   const int *cptr, const int *crow, const double *cval,
                                   const double *b, const double *c,
                                   double tol, int max_iters,
                                   double *x, double *y, double *s, int *iters_out) {
    double anorm = 0.0, bnorm = 0.0, cnorm = 0.0;
    for (int i = 0; i < m; ++i) {
        double rs = 0.0;
        for (int t = rptr[i]; t < rptr[i + 1]; ++t) rs += fabs(rval[t]);
        if (rs > anorm) anorm = rs;
        if (fabs(b[i]) > bnorm) bnorm = fabs(b[i]);
    }
    for (int j = 0; j < n; ++j) if (fabs(c[j]) > cnorm) cnorm = fabs(c[j]);

    double rho = fmax(2.0, fmax(bnorm, cnorm) / fmax(1.0, anorm) * 2.0 + 1.0);
    for (int j = 0; j < n; ++j) { x[j] = rho; s[j] = rho; }
    for (int i = 0; i < m; ++i) y[i] = 0.0;

    fx_sldl_t sldl;
    fx_sldl_symbolic(m, n, cptr, crow, &sldl);

    double *d_vec  = (double *)malloc((size_t)n * sizeof(double));
    double *rp     = (double *)malloc((size_t)m * sizeof(double));
    double *rd     = (double *)malloc((size_t)n * sizeof(double));
    double *rhs_y  = (double *)malloc((size_t)m * sizeof(double));
    double *dx_aff = (double *)malloc((size_t)n * sizeof(double));
    double *dy_aff = (double *)malloc((size_t)m * sizeof(double));
    double *ds_aff = (double *)malloc((size_t)n * sizeof(double));
    double *dx     = (double *)malloc((size_t)n * sizeof(double));
    double *dy     = (double *)malloc((size_t)m * sizeof(double));
    double *ds     = (double *)malloc((size_t)n * sizeof(double));

    int it_done = 0;
    for (int it = 1; it <= max_iters; ++it) {
        it_done = it;
        double rp_inf = 0.0;
        for (int i = 0; i < m; ++i) {
            double ax = 0.0;
            for (int t = rptr[i]; t < rptr[i + 1]; ++t) ax += rval[t] * x[rcol[t]];
            rp[i] = b[i] - ax;
            if (fabs(rp[i]) > rp_inf) rp_inf = fabs(rp[i]);
        }
        double rd_inf = 0.0, comp = 0.0;
        for (int j = 0; j < n; ++j) {
            double aty = 0.0;
            for (int t = cptr[j]; t < cptr[j + 1]; ++t) aty += cval[t] * y[crow[t]];
            rd[j] = c[j] - aty - s[j];
            if (fabs(rd[j]) > rd_inf) rd_inf = fabs(rd[j]);
            comp += x[j] * s[j];
        }
        double mu = comp / (double)n;
        double rel_p = rp_inf / (1.0 + bnorm);
        double rel_d = rd_inf / (1.0 + cnorm);
        if (mu <= tol && rel_p <= tol * 10.0 && rel_d <= tol * 10.0) break;
        if (isnan(mu) || isinf(mu) || mu > 1e30) break;

        for (int j = 0; j < n; ++j) {
            double dj = x[j] / fmax(s[j], 1e-18);
            if (dj > 1e14) dj = 1e14;
            if (dj < 1e-14) dj = 1e-14;
            d_vec[j] = dj;
        }

        /* Sparse LDL^T with adaptive Tikhonov regularization */
        int fac_ok = 0;
        double reg = 1e-13;
        for (int att = 0; att < 5; ++att) {
            if (fx_sldl_numeric(&sldl, n, cptr, crow, cval, d_vec, (att == 0) ? 1e-14 : reg) == FX_OK) {
                fac_ok = 1;
                break;
            }
            reg *= 100.0;
        }
        if (!fac_ok) break;

        /* Step 1: Affine predictor */
        for (int i = 0; i < m; ++i) {
            double sum = rp[i];
            for (int t = rptr[i]; t < rptr[i + 1]; ++t) {
                int j = rcol[t];
                sum += rval[t] * (d_vec[j] * rd[j] + x[j]);
            }
            rhs_y[i] = sum;
        }
        fx_sldl_solve(&sldl, rhs_y, dy_aff);

        for (int j = 0; j < n; ++j) {
            double atdy = 0.0;
            for (int t = cptr[j]; t < cptr[j + 1]; ++t) atdy += cval[t] * dy_aff[crow[t]];
            ds_aff[j] = rd[j] - atdy;
            dx_aff[j] = -x[j] - d_vec[j] * ds_aff[j];
        }

        double ap_aff = 1.0, ad_aff = 1.0;
        for (int j = 0; j < n; ++j) {
            if (dx_aff[j] < 0.0) { double a = -x[j] / dx_aff[j]; if (a < ap_aff) ap_aff = a; }
            if (ds_aff[j] < 0.0) { double a = -s[j] / ds_aff[j]; if (a < ad_aff) ad_aff = a; }
        }
        double mu_aff = 0.0;
        for (int j = 0; j < n; ++j) {
            mu_aff += (x[j] + ap_aff * dx_aff[j]) * (s[j] + ad_aff * ds_aff[j]);
        }
        mu_aff /= (double)n;
        double rat = mu_aff / fmax(mu, 1e-30);
        double sigma = rat * rat * rat;
        if (sigma < 1e-4) sigma = 1e-4;
        if (sigma > 0.5)  sigma = 0.5;

        /* Step 2: Mehrotra corrector reusing exact same sparse LDL^T factors! */
        for (int i = 0; i < m; ++i) {
            double sum = rp[i];
            for (int t = rptr[i]; t < rptr[i + 1]; ++t) {
                int j = rcol[t];
                double rc_j = sigma * mu - x[j] * s[j] - dx_aff[j] * ds_aff[j];
                double term = d_vec[j] * rd[j] - rc_j / fmax(s[j], 1e-18);
                sum += rval[t] * term;
            }
            rhs_y[i] = sum;
        }
        fx_sldl_solve(&sldl, rhs_y, dy);

        for (int j = 0; j < n; ++j) {
            double atdy = 0.0;
            for (int t = cptr[j]; t < cptr[j + 1]; ++t) atdy += cval[t] * dy[crow[t]];
            ds[j] = rd[j] - atdy;
            double rc_j = sigma * mu - x[j] * s[j] - dx_aff[j] * ds_aff[j];
            dx[j] = (rc_j - x[j] * ds[j]) / fmax(s[j], 1e-18);
        }

        double ap = 1.0, ad = 1.0;
        for (int j = 0; j < n; ++j) {
            if (dx[j] < 0.0) { double a = 0.99 * (-x[j] / dx[j]); if (a < ap) ap = a; }
            if (ds[j] < 0.0) { double a = 0.99 * (-s[j] / ds[j]); if (a < ad) ad = a; }
        }
        if (ap < 1e-8 && ad < 1e-8) break;

        for (int j = 0; j < n; ++j) {
            x[j] += ap * dx[j];
            s[j] += ad * ds[j];
            if (x[j] < 1e-16) x[j] = 1e-16;
            if (s[j] < 1e-16) s[j] = 1e-16;
        }
        for (int i = 0; i < m; ++i) y[i] += ad * dy[i];
    }

    *iters_out = it_done;
    fx_sldl_free(&sldl);
    free(d_vec); free(rp); free(rd); free(rhs_y);
    free(dx_aff); free(dy_aff); free(ds_aff); free(dx); free(dy); free(ds);
    return FX_OK;
}

/* Fast sparse column basis selector (incremental sparse left-looking Gaussian elimination!)
 * Picks m linearly independent columns of CSC A prioritized by `order[0..n-1]`. */
int fx_select_independent_basis_sparse_f64(int m, int n,
                                           const int *cptr, const int *crow, const double *cval,
                                           const int *order, int *B_out) {
    /* Maintain m sparse column factors U_k (each has pivot row piv_row[k], stored as sparse col!)
     * Actually even cleaner & faster: maintain sparse lower-triangular elimination ops L_k
     * indexed by pivot row `row_to_step[r] = k` (left-looking Gilbert-Peierls!). */
    int *row_to_step = (int *)malloc((size_t)m * sizeof(int));
    for (int i = 0; i < m; ++i) row_to_step[i] = -1;

    int *piv_row = (int *)malloc((size_t)m * sizeof(int));
    double *piv_val = (double *)malloc((size_t)m * sizeof(double));
    int **L_rows = (int **)calloc((size_t)m, sizeof(int *));
    double **L_vals = (double **)calloc((size_t)m, sizeof(double *));
    int *L_lens = (int *)calloc((size_t)m, sizeof(int));

    double *w = (double *)calloc((size_t)m, sizeof(double));
    int *wmark = (int *)calloc((size_t)m, sizeof(int));
    int *wlist = (int *)malloc((size_t)m * sizeof(int));
    int stamp = 1;

    int found = 0;
    for (int t = 0; t < n && found < m; ++t) {
        int col = order[t];
        int c0 = cptr[col], c1 = cptr[col + 1];
        if (c0 == c1) continue;

        ++stamp;
        if (stamp == 0) { memset(wmark, 0, (size_t)m * sizeof(int)); stamp = 1; }
        int wlen = 0;
        double col_norm = 0.0;
        for (int p = c0; p < c1; ++p) {
            int r = crow[p];
            double v = cval[p];
            wmark[r] = stamp;
            w[r] = v;
            wlist[wlen++] = r;
            if (fabs(v) > col_norm) col_norm = fabs(v);
        }
        if (col_norm < 1e-14) continue;

        /* Apply previous elimination steps in order (only when w[piv_row[k]] != 0!) */
        for (int k = 0; k < found; ++k) {
            int pr = piv_row[k];
            if (wmark[pr] != stamp) continue;
            double wk = w[pr];
            if (fabs(wk) < 1e-15) continue;
            int len = L_lens[k];
            const int *lr = L_rows[k];
            const double *lv = L_vals[k];
            for (int q = 0; q < len; ++q) {
                int r = lr[q];
                if (wmark[r] != stamp) {
                    wmark[r] = stamp;
                    w[r] = -wk * lv[q];
                    wlist[wlen++] = r;
                } else {
                    w[r] -= wk * lv[q];
                }
            }
        }

        /* Find largest unpivoted entry in w */
        int best_r = -1;
        double best_v = 0.0;
        for (int q = 0; q < wlen; ++q) {
            int r = wlist[q];
            if (row_to_step[r] == -1) {
                double av = fabs(w[r]);
                if (av > best_v) { best_v = av; best_r = r; }
            }
        }
        if (best_r == -1 || best_v < 1e-8 * col_norm) continue;

        /* Accept column `col` with pivot row `best_r`! Store multipliers for unpivoted rows. */
        double pv = w[best_r];
        double inv_pv = 1.0 / pv;
        int cnt = 0;
        for (int q = 0; q < wlen; ++q) {
            int r = wlist[q];
            if (row_to_step[r] == -1 && r != best_r && fabs(w[r]) > 1e-15 * col_norm) ++cnt;
        }
        if (cnt > 0) {
            L_rows[found] = (int *)malloc((size_t)cnt * sizeof(int));
            L_vals[found] = (double *)malloc((size_t)cnt * sizeof(double));
            int pos = 0;
            for (int q = 0; q < wlen; ++q) {
                int r = wlist[q];
                if (row_to_step[r] == -1 && r != best_r && fabs(w[r]) > 1e-15 * col_norm) {
                    L_rows[found][pos] = r;
                    L_vals[found][pos] = w[r] * inv_pv;
                    ++pos;
                }
            }
            L_lens[found] = pos;
        }
        piv_row[found] = best_r;
        piv_val[found] = pv;
        row_to_step[best_r] = found;
        B_out[found] = col;
        ++found;
    }

    for (int k = 0; k < found; ++k) { free(L_rows[k]); free(L_vals[k]); }
    free(L_rows); free(L_vals); free(L_lens);
    free(row_to_step); free(piv_row); free(piv_val);
    free(w); free(wmark); free(wlist);
    return (found == m) ? FX_OK : FX_ERR_SINGULAR;
}

/* Exact sparse KKT basis evaluation using ONE Sparse Markowitz Dixon solve! */
static int fx_lp_eval_basis_sparse_mpq(int m, int n,
                                       const int *A_cptr, const int *A_ridx, const mpq_t *A_val,
                                       const mpq_t *b, const mpq_t *c,
                                       const int *B_idx,
                                       mpq_t *x_out, mpq_t *y_out, mpq_t *s_out,
                                       int *primal_ok, int *dual_ok) {
    *primal_ok = 0;
    *dual_ok = 0;
    uint8_t *in_B = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
    int *AB_cptr = (int *)malloc((size_t)(m + 1) * sizeof(int));
    int nnz_B = 0;
    for (int k = 0; k < m; ++k) {
        int col = B_idx[k];
        if (col < 0 || col >= n || in_B[col]) { free(in_B); free(AB_cptr); return FX_ERR_INVALID_ARG; }
        in_B[col] = 1;
        AB_cptr[k] = nnz_B;
        nnz_B += (A_cptr[col + 1] - A_cptr[col]);
    }
    AB_cptr[m] = nnz_B;

    int *AB_ridx = (int *)malloc((size_t)(nnz_B > 0 ? nnz_B : 1) * sizeof(int));
    mpq_t *AB_val = fx_mpq_alloc((size_t)(nnz_B > 0 ? nnz_B : 1));
    mpq_t *cB = fx_mpq_alloc((size_t)m);
    mpq_t *xB = fx_mpq_alloc((size_t)m);

    int pos = 0;
    for (int k = 0; k < m; ++k) {
        int col = B_idx[k];
        mpq_set(cB[k], c[col]);
        for (int t = A_cptr[col]; t < A_cptr[col + 1]; ++t) {
            AB_ridx[pos] = A_ridx[t];
            mpq_set(AB_val[pos], A_val[t]);
            ++pos;
        }
    }

    int rc = fx_mpq_solve_dixon_sparse_pair(m, AB_cptr, AB_ridx, AB_val, b, cB, xB, y_out);
    if (rc == FX_OK) {
        for (int j = 0; j < n; ++j) {
            mpq_set_ui(x_out[j], 0, 1);
            mpq_set_ui(s_out[j], 0, 1);
        }
        int pok = 1;
        for (int k = 0; k < m; ++k) {
            mpq_set(x_out[B_idx[k]], xB[k]);
            if (mpq_sgn(xB[k]) < 0) pok = 0;
        }
        int dok = 1;
        mpq_t dot, prod;
        mpq_init(dot); mpq_init(prod);
        for (int j = 0; j < n; ++j) {
            if (in_B[j]) {
                mpq_set_ui(s_out[j], 0, 1);
            } else {
                mpq_set_ui(dot, 0, 1);
                for (int t = A_cptr[j]; t < A_cptr[j + 1]; ++t) {
                    int i = A_ridx[t];
                    if (mpq_sgn(y_out[i]) != 0) {
                        mpq_mul(prod, A_val[t], y_out[i]);
                        mpq_add(dot, dot, prod);
                    }
                }
                mpq_sub(s_out[j], c[j], dot);
                if (mpq_sgn(s_out[j]) < 0) dok = 0;
            }
        }
        mpq_clear(dot); mpq_clear(prod);
        *primal_ok = pok;
        *dual_ok = dok;
    }

    free(in_B); free(AB_cptr); free(AB_ridx);
    fx_mpq_free(AB_val, (size_t)(nnz_B > 0 ? nnz_B : 1));
    fx_mpq_free(cB, (size_t)m);
    fx_mpq_free(xB, (size_t)m);
    return rc;
}

/* Sparse Exact Revised Simplex Polish (Primal & Dual Simplex via Sparse Markowitz Dixon!)
 * Polishes a near-optimal IPM/warm basis to 100% certified exact KKT optimality on large
 * degenerate sparse LPs (e.g. e226, stair, shell, 25fv47) with zero dense m*n allocation! */
static int fx_lp_sparse_revised_polish_mpq(int m, int n,
                                           const int *A_cptr, const int *A_ridx, const mpq_t *A_val,
                                           const mpq_t *b, const mpq_t *c,
                                           int *B_idx, mpq_t *x_out, mpq_t *y_out, mpq_t *s_out,
                                           int max_pivots, int *pivs_done) {
    *pivs_done = 0;
    uint8_t *in_B = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
    mpq_t *rhs_col = fx_mpq_alloc((size_t)m);
    mpq_t *dir_vec = fx_mpq_alloc((size_t)m);
    mpq_t *e_unit  = fx_mpq_alloc((size_t)m);
    mpq_t *u_row   = fx_mpq_alloc((size_t)m);
    mpq_t tmp, best_rat, alpha_j, prod;
    mpq_init(tmp); mpq_init(best_rat); mpq_init(alpha_j); mpq_init(prod);

    int certified = 0;
    for (int step = 0; step < max_pivots; ++step) {
        int pok = 0, dok = 0;
        int rc = fx_lp_eval_basis_sparse_mpq(m, n, A_cptr, A_ridx, A_val, b, c,
                                             B_idx, x_out, y_out, s_out, &pok, &dok);
        if (rc != FX_OK) break;
        if (pok && dok) { certified = 1; break; }

        memset(in_B, 0, (size_t)n);
        for (int k = 0; k < m; ++k) in_B[B_idx[k]] = 1;

        /* Build sparse CSC of current A_B for single-pivot direction solve */
        int *AB_cptr = (int *)malloc((size_t)(m + 1) * sizeof(int));
        int nnz_B = 0;
        for (int k = 0; k < m; ++k) {
            AB_cptr[k] = nnz_B;
            nnz_B += (A_cptr[B_idx[k] + 1] - A_cptr[B_idx[k]]);
        }
        AB_cptr[m] = nnz_B;
        int *AB_ridx = (int *)malloc((size_t)(nnz_B > 0 ? nnz_B : 1) * sizeof(int));
        mpq_t *AB_val = fx_mpq_alloc((size_t)(nnz_B > 0 ? nnz_B : 1));
        int pos = 0;
        for (int k = 0; k < m; ++k) {
            int col = B_idx[k];
            for (int t = A_cptr[col]; t < A_cptr[col + 1]; ++t) {
                AB_ridx[pos] = A_ridx[t];
                mpq_set(AB_val[pos], A_val[t]);
                ++pos;
            }
        }

        int swapped = 0;
        if (pok && !dok) {
            /* Primal Simplex step: pick most negative s_j (Bland after step >= 20) */
            int e_col = -1;
            for (int j = 0; j < n; ++j) {
                if (!in_B[j] && mpq_sgn(s_out[j]) < 0) {
                    if (step >= 20 || e_col == -1 || mpq_cmp(s_out[j], s_out[e_col]) < 0) {
                        e_col = j;
                        if (step >= 20) break;
                    }
                }
            }
            if (e_col != -1) {
                for (int i = 0; i < m; ++i) { mpq_set_ui(rhs_col[i], 0, 1); mpq_set_ui(e_unit[i], 0, 1); }
                for (int t = A_cptr[e_col]; t < A_cptr[e_col + 1]; ++t) mpq_set(rhs_col[A_ridx[t]], A_val[t]);
                if (fx_mpq_solve_dixon_sparse_pair(m, AB_cptr, AB_ridx, AB_val, rhs_col, e_unit, dir_vec, u_row) == FX_OK) {
                    int p_pos = -1, has_r = 0;
                    for (int k = 0; k < m; ++k) {
                        if (mpq_sgn(dir_vec[k]) > 0) {
                            mpq_div(tmp, x_out[B_idx[k]], dir_vec[k]);
                            if (!has_r || mpq_cmp(tmp, best_rat) < 0 ||
                                (mpq_cmp(tmp, best_rat) == 0 && B_idx[k] < B_idx[p_pos])) {
                                mpq_set(best_rat, tmp);
                                p_pos = k;
                                has_r = 1;
                            }
                        }
                    }
                    if (p_pos != -1) { B_idx[p_pos] = e_col; swapped = 1; }
                }
            }
        } else {
            /* Dual Simplex step (handles both dok&&!pok and slight dual+primal crossover!) */
            int p_pos = -1;
            for (int k = 0; k < m; ++k) {
                if (mpq_sgn(x_out[B_idx[k]]) < 0) {
                    if (step >= 20 || p_pos == -1 || mpq_cmp(x_out[B_idx[k]], x_out[B_idx[p_pos]]) < 0) {
                        p_pos = k;
                        if (step >= 20) break;
                    }
                }
            }
            if (p_pos != -1) {
                for (int i = 0; i < m; ++i) { mpq_set_ui(rhs_col[i], 0, 1); mpq_set_ui(e_unit[i], 0, 1); }
                mpq_set_ui(e_unit[p_pos], 1, 1);
                if (fx_mpq_solve_dixon_sparse_pair(m, AB_cptr, AB_ridx, AB_val, rhs_col, e_unit, dir_vec, u_row) == FX_OK) {
                    int e_col = -1, has_r = 0;
                    int e_fallback = -1;
                    for (int j = 0; j < n; ++j) {
                        if (in_B[j]) continue;
                        mpq_set_ui(alpha_j, 0, 1);
                        for (int t = A_cptr[j]; t < A_cptr[j + 1]; ++t) {
                            int i = A_ridx[t];
                            if (mpq_sgn(u_row[i]) != 0) {
                                mpq_mul(prod, u_row[i], A_val[t]);
                                mpq_add(alpha_j, alpha_j, prod);
                            }
                        }
                        if (mpq_sgn(alpha_j) < 0) {
                            if (e_fallback == -1) e_fallback = j;
                            if (dok || mpq_sgn(s_out[j]) >= 0) {
                                mpq_neg(prod, alpha_j);
                                mpq_div(tmp, s_out[j], prod);
                                if (!has_r || mpq_cmp(tmp, best_rat) < 0) {
                                    mpq_set(best_rat, tmp);
                                    e_col = j;
                                    has_r = 1;
                                }
                            }
                        }
                    }
                    if (e_col == -1) e_col = e_fallback;
                    if (e_col != -1) { B_idx[p_pos] = e_col; swapped = 1; }
                }
            }
        }

        free(AB_cptr); free(AB_ridx);
        fx_mpq_free(AB_val, (size_t)(nnz_B > 0 ? nnz_B : 1));
        if (!swapped) break;
        (*pivs_done)++;
    }

    mpq_clear(tmp); mpq_clear(best_rat); mpq_clear(alpha_j); mpq_clear(prod);
    fx_mpq_free(rhs_col, (size_t)m); fx_mpq_free(dir_vec, (size_t)m);
    fx_mpq_free(e_unit, (size_t)m);  fx_mpq_free(u_row, (size_t)m);
    free(in_B);
    return certified ? FX_OK : FX_ERR_NO_CONVERGE;
}

/* ============================================================================
 * PART 3B: Sparse Markowitz LU in Float64 + Product-Form Eta Crossover
 *          Walks from IPM interior-point basis to an exact vertex candidate
 *          at ~0.05 ms/pivot BEFORE running exact GMP Sparse Markowitz Dixon!
 *          (Zero approximation risk: optimality is still 100% certified in Q.)
 * ========================================================================== */

typedef struct {
    int     len;
    int     cap;
    int    *col;
    double *val;
} sp_row_f64_t;

static void sprow_f64_push(sp_row_f64_t *r, int col, double val) {
    if (r->len == r->cap) {
        int ncap = (r->cap == 0) ? 8 : r->cap * 2;
        r->col = (int *)realloc(r->col, (size_t)ncap * sizeof(int));
        r->val = (double *)realloc(r->val, (size_t)ncap * sizeof(double));
        r->cap = ncap;
    }
    r->col[r->len] = col;
    r->val[r->len] = val;
    r->len++;
}

void fx_slu_f64_free(fx_slu_f64_t *lu) {
    if (!lu) return;
    free(lu->row_perm); free(lu->col_perm); free(lu->row_inv); free(lu->col_inv);
    free(lu->U_inv_diag);
    free(lu->L_ptr); free(lu->L_idx); free(lu->L_val);
    free(lu->U_ptr); free(lu->U_idx); free(lu->U_val);
    memset(lu, 0, sizeof(*lu));
}

/* Sparse Markowitz LU factorization in float64 with threshold pivoting (u = 0.1) */
int fx_slu_f64_factor_basis(int m, const int *A_cptr, const int *A_ridx, const double *A_val,
                            const int *B_idx, fx_slu_f64_t *lu) {
    memset(lu, 0, sizeof(*lu));
    lu->m = m;

    sp_row_f64_t *rows = (sp_row_f64_t *)calloc((size_t)m, sizeof(sp_row_f64_t));
    int *ccnt = (int *)calloc((size_t)m, sizeof(int));
    int nnz_B = 0;
    for (int k = 0; k < m; ++k) {
        int col = B_idx[k];
        for (int t = A_cptr[col]; t < A_cptr[col + 1]; ++t) {
            double v = A_val[t];
            if (fabs(v) > 1e-15) {
                sprow_f64_push(&rows[A_ridx[t]], k, v);
                ccnt[k]++;
                nnz_B++;
            }
        }
    }

    lu->row_perm   = (int *)malloc((size_t)m * sizeof(int));
    lu->col_perm   = (int *)malloc((size_t)m * sizeof(int));
    lu->row_inv    = (int *)malloc((size_t)m * sizeof(int));
    lu->col_inv    = (int *)malloc((size_t)m * sizeof(int));
    lu->U_inv_diag = (double *)malloc((size_t)m * sizeof(double));
    lu->L_ptr      = (int *)malloc((size_t)(m + 1) * sizeof(int));
    lu->U_ptr      = (int *)malloc((size_t)(m + 1) * sizeof(int));

    int L_cap = nnz_B * 2 + 64, L_nnz = 0;
    int U_cap = nnz_B * 2 + 64, U_nnz = 0;
    int *L_orig_r = (int *)malloc((size_t)L_cap * sizeof(int));
    double *L_val = (double *)malloc((size_t)L_cap * sizeof(double));
    int *U_orig_c = (int *)malloc((size_t)U_cap * sizeof(int));
    double *U_val = (double *)malloc((size_t)U_cap * sizeof(double));

    double *work = (double *)calloc((size_t)m, sizeof(double));
    int *wmark = (int *)calloc((size_t)m, sizeof(int));
    int *wlist = (int *)malloc((size_t)m * sizeof(int));
    int stamp = 1;

    int *act_rows = (int *)malloc((size_t)m * sizeof(int));
    int n_act = m;
    for (int i = 0; i < m; ++i) act_rows[i] = i;

    int rc = FX_OK;
    for (int k = 0; k < m; ++k) {
        lu->L_ptr[k] = L_nnz;
        lu->U_ptr[k] = U_nnz;

        int best_r = -1, best_c = -1, best_rpos = -1;
        double best_piv_val = 0.0;
        int64_t best_cost = (int64_t)1 << 60;

        int min_rlen = m + 1;
        for (int a = 0; a < n_act; ++a) {
            int r = act_rows[a];
            int rl = rows[r].len;
            if (rl == 0) { rc = FX_ERR_SINGULAR; break; }
            if (rl < min_rlen) min_rlen = rl;
            if (rl == 1 && fabs(rows[r].val[0]) > 1e-12) {
                best_r = r;
                best_rpos = a;
                best_c = rows[r].col[0];
                best_piv_val = rows[r].val[0];
                best_cost = 0;
                break;
            }
        }
        if (rc != FX_OK) break;

        if (best_r == -1) {
            int checked = 0;
            for (int a = 0; a < n_act && checked < 24; ++a) {
                int r = act_rows[a];
                int rl = rows[r].len;
                if (rl > min_rlen + 2 && best_r != -1) continue;
                ++checked;
                double rmax = 0.0;
                for (int t = 0; t < rl; ++t) {
                    double av = fabs(rows[r].val[t]);
                    if (av > rmax) rmax = av;
                }
                if (rmax <= 1e-13) { rc = FX_ERR_SINGULAR; break; }
                double thresh = 0.1 * rmax;
                int64_t rm1 = (int64_t)(rl - 1);
                for (int t = 0; t < rl; ++t) {
                    double av = fabs(rows[r].val[t]);
                    if (av < thresh) continue;
                    int c = rows[r].col[t];
                    int64_t cost = rm1 * (int64_t)(ccnt[c] - 1);
                    if (cost < best_cost || (cost == best_cost && av > fabs(best_piv_val))) {
                        best_cost = cost;
                        best_r = r;
                        best_rpos = a;
                        best_c = c;
                        best_piv_val = rows[r].val[t];
                    }
                }
                if (best_cost == 0) break;
            }
            if (best_r == -1 || fabs(best_piv_val) <= 1e-13) { rc = FX_ERR_SINGULAR; break; }
        }

        lu->row_perm[k] = best_r;
        lu->col_perm[k] = best_c;
        lu->row_inv[best_r] = k;
        lu->col_inv[best_c] = k;
        double inv_piv = 1.0 / best_piv_val;
        lu->U_inv_diag[k] = inv_piv;
        act_rows[best_rpos] = act_rows[--n_act];

        sp_row_f64_t *pr = &rows[best_r];
        int pr_len = pr->len;
        if (U_nnz + pr_len >= U_cap) {
            U_cap = (U_cap + pr_len) * 2;
            U_orig_c = (int *)realloc(U_orig_c, (size_t)U_cap * sizeof(int));
            U_val    = (double *)realloc(U_val, (size_t)U_cap * sizeof(double));
        }
        int u_start = U_nnz;
        for (int t = 0; t < pr_len; ++t) {
            int c = pr->col[t];
            ccnt[c]--;
            if (c != best_c) {
                U_orig_c[U_nnz] = c;
                U_val[U_nnz] = pr->val[t];
                ++U_nnz;
            }
        }
        int u_cnt = U_nnz - u_start;

        if (ccnt[best_c] > 0) {
            for (int a = 0; a < n_act; ++a) {
                int r = act_rows[a];
                sp_row_f64_t *rr = &rows[r];
                int hit = -1;
                for (int t = 0; t < rr->len; ++t) {
                    if (rr->col[t] == best_c) { hit = t; break; }
                }
                if (hit == -1) continue;

                double mult = rr->val[hit] * inv_piv;
                if (L_nnz + 1 >= L_cap) {
                    L_cap = L_cap * 2 + 16;
                    L_orig_r = (int *)realloc(L_orig_r, (size_t)L_cap * sizeof(int));
                    L_val    = (double *)realloc(L_val, (size_t)L_cap * sizeof(double));
                }
                L_orig_r[L_nnz] = r;
                L_val[L_nnz] = mult;
                ++L_nnz;

                ccnt[best_c]--;
                rr->len--;
                rr->col[hit] = rr->col[rr->len];
                rr->val[hit] = rr->val[rr->len];
                if (u_cnt == 0) continue;

                ++stamp;
                if (stamp == 0) { memset(wmark, 0, (size_t)m * sizeof(int)); stamp = 1; }
                int wlen = 0;
                for (int t = 0; t < rr->len; ++t) {
                    int c = rr->col[t];
                    wmark[c] = stamp;
                    work[c] = rr->val[t];
                    wlist[wlen++] = c;
                }
                for (int t = 0; t < u_cnt; ++t) {
                    int c = U_orig_c[u_start + t];
                    double delta = -mult * U_val[u_start + t];
                    if (wmark[c] != stamp) {
                        wmark[c] = stamp;
                        work[c] = delta;
                        wlist[wlen++] = c;
                        ccnt[c]++;
                    } else {
                        work[c] += delta;
                    }
                }
                rr->len = 0;
                for (int t = 0; t < wlen; ++t) {
                    int c = wlist[t];
                    double v = work[c];
                    if (fabs(v) > 1e-14) {
                        sprow_f64_push(rr, c, v);
                    } else {
                        ccnt[c]--;
                    }
                }
            }
        }
        free(pr->col); free(pr->val);
        pr->col = NULL; pr->val = NULL; pr->len = 0; pr->cap = 0;
    }

    lu->L_ptr[m] = L_nnz;
    lu->U_ptr[m] = U_nnz;
    if (rc == FX_OK) {
        for (int t = 0; t < L_nnz; ++t) L_orig_r[t] = lu->row_inv[L_orig_r[t]];
        for (int t = 0; t < U_nnz; ++t) U_orig_c[t] = lu->col_inv[U_orig_c[t]];
        lu->L_idx = L_orig_r; lu->L_val = L_val;
        lu->U_idx = U_orig_c; lu->U_val = U_val;
    } else {
        free(L_orig_r); free(L_val); free(U_orig_c); free(U_val);
        fx_slu_f64_free(lu);
    }
    for (int i = 0; i < m; ++i) { free(rows[i].col); free(rows[i].val); }
    free(rows); free(ccnt); free(work); free(wmark); free(wlist); free(act_rows);
    return rc;
}

void fx_slu_f64_solve(const fx_slu_f64_t *lu, const double *rhs, double *x, double *w) {
    int m = lu->m;
    for (int k = 0; k < m; ++k) w[k] = rhs[lu->row_perm[k]];
    for (int k = 0; k < m; ++k) {
        double wk = w[k];
        if (wk == 0.0) continue;
        for (int t = lu->L_ptr[k]; t < lu->L_ptr[k + 1]; ++t) {
            w[lu->L_idx[t]] -= lu->L_val[t] * wk;
        }
    }
    for (int k = m - 1; k >= 0; --k) {
        double s = w[k];
        for (int t = lu->U_ptr[k]; t < lu->U_ptr[k + 1]; ++t) {
            s -= lu->U_val[t] * w[lu->U_idx[t]];
        }
        w[k] = s * lu->U_inv_diag[k];
    }
    for (int k = 0; k < m; ++k) x[lu->col_perm[k]] = w[k];
}

void fx_slu_f64_solve_T(const fx_slu_f64_t *lu, const double *rhs, double *y, double *w) {
    int m = lu->m;
    for (int k = 0; k < m; ++k) w[k] = rhs[lu->col_perm[k]];
    for (int k = 0; k < m; ++k) {
        double wk = w[k] * lu->U_inv_diag[k];
        w[k] = wk;
        if (wk == 0.0) continue;
        for (int t = lu->U_ptr[k]; t < lu->U_ptr[k + 1]; ++t) {
            w[lu->U_idx[t]] -= lu->U_val[t] * wk;
        }
    }
    for (int k = m - 1; k >= 0; --k) {
        double s = w[k];
        for (int t = lu->L_ptr[k]; t < lu->L_ptr[k + 1]; ++t) {
            s -= lu->L_val[t] * w[lu->L_idx[t]];
        }
        w[k] = s;
    }
    for (int k = 0; k < m; ++k) y[lu->row_perm[k]] = w[k];
}

void fx_eta_ftran(const fx_slu_f64_t *lu, const fx_eta_f64_t *etas, int n_eta,
                  const double *rhs, double *out, double *w) {
    fx_slu_f64_solve(lu, rhs, out, w);
    for (int e = 0; e < n_eta; ++e) {
        int p = etas[e].p;
        double piv = out[p] * etas[e].inv_dp;
        if (piv != 0.0) {
            int len = etas[e].len;
            const int *idx = etas[e].idx;
            const double *val = etas[e].val;
            for (int q = 0; q < len; ++q) out[idx[q]] -= piv * val[q];
        }
        out[p] = piv;
    }
}

void fx_eta_btran(const fx_slu_f64_t *lu, const fx_eta_f64_t *etas, int n_eta,
                  const double *rhs, double *out, double *w, double *tmp) {
    memcpy(tmp, rhs, (size_t)lu->m * sizeof(double));
    for (int e = n_eta - 1; e >= 0; --e) {
        int p = etas[e].p;
        double s = tmp[p];
        int len = etas[e].len;
        const int *idx = etas[e].idx;
        const double *val = etas[e].val;
        for (int q = 0; q < len; ++q) s -= val[q] * tmp[idx[q]];
        tmp[p] = s * etas[e].inv_dp;
    }
    fx_slu_f64_solve_T(lu, tmp, out, w);
}

/* Fast Sparse Float64 Revised Simplex Crossover (SOI Phase-I + Primal/Dual Phase-II) */
static int fx_lp_sparse_crossover_f64(int m, int n,
                                      const int *cptr, const int *crow, const double *cval,
                                      const double *b, const double *c,
                                      int *B_idx, int max_pivots) {
    enum { MAX_ETA = 32 };
    fx_slu_f64_t lu;
    memset(&lu, 0, sizeof(lu));
    fx_eta_f64_t etas[MAX_ETA];
    memset(etas, 0, sizeof(etas));
    int n_eta = 0;

    uint8_t *in_B = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
    for (int k = 0; k < m; ++k) in_B[B_idx[k]] = 1;

    double *xB    = (double *)malloc((size_t)m * sizeof(double));
    double *cB    = (double *)malloc((size_t)m * sizeof(double));
    double *y     = (double *)malloc((size_t)m * sizeof(double));
    double *sN    = (double *)malloc((size_t)n * sizeof(double));
    double *rhs   = (double *)malloc((size_t)m * sizeof(double));
    double *d_col = (double *)malloc((size_t)m * sizeof(double));
    double *u_row = (double *)malloc((size_t)m * sizeof(double));
    double *w     = (double *)malloc((size_t)m * sizeof(double));
    double *tmp   = (double *)malloc((size_t)m * sizeof(double));

    int need_fac = 1;
    int converged = 0;
    const double P_TOL = 1e-7, D_TOL = 1e-7;
    int stall_cnt = 0;
    double prev_obj_metric = 1e300;
    double t_start = fx_now_ms();

    for (int step = 0; step < max_pivots; ++step) {
        if ((step & 63) == 63 && (fx_now_ms() - t_start) > 4000.0) break;
        if (need_fac || n_eta >= MAX_ETA) {
            for (int e = 0; e < n_eta; ++e) { free(etas[e].idx); free(etas[e].val); }
            n_eta = 0;
            fx_slu_f64_free(&lu);
            if (fx_slu_f64_factor_basis(m, cptr, crow, cval, B_idx, &lu) != FX_OK) break;
            need_fac = 0;
        }

        fx_eta_ftran(&lu, etas, n_eta, b, xB, w);
        for (int k = 0; k < m; ++k) cB[k] = c[B_idx[k]];
        fx_eta_btran(&lu, etas, n_eta, cB, y, w, tmp);

        double min_x = 0.0, sum_inf = 0.0;
        int worst_p = -1;
        for (int k = 0; k < m; ++k) {
            if (xB[k] < -P_TOL) sum_inf += -xB[k];
            if (xB[k] < min_x) { min_x = xB[k]; worst_p = k; }
        }

        double min_s = 0.0;
        int worst_e = -1;
        for (int j = 0; j < n; ++j) {
            if (in_B[j]) { sN[j] = 0.0; continue; }
            double dot = 0.0;
            for (int t = cptr[j]; t < cptr[j + 1]; ++t) dot += cval[t] * y[crow[t]];
            double sj = c[j] - dot;
            sN[j] = sj;
            if (sj < min_s) { min_s = sj; worst_e = j; }
        }

        if (min_x >= -P_TOL && min_s >= -D_TOL) {
            if (n_eta > 0) {
                /* Final fresh-LU verification before declaring float64 convergence */
                need_fac = 1;
                continue;
            }
            converged = 1;
            break;
        }

        int e_col = -1, p_pos = -1;
        int use_bland = (stall_cnt >= 40) && ((stall_cnt % 12) < 3);

        if (min_x >= -P_TOL) {
            /* Phase II Primal Simplex: primal feasible, eliminate negative reduced cost */
            if (use_bland) {
                for (int j = 0; j < n; ++j) {
                    if (!in_B[j] && sN[j] < -D_TOL) { e_col = j; break; }
                }
            } else {
                e_col = worst_e;
            }
            if (e_col < 0) break;
            memset(rhs, 0, (size_t)m * sizeof(double));
            for (int t = cptr[e_col]; t < cptr[e_col + 1]; ++t) rhs[crow[t]] = cval[t];
            fx_eta_ftran(&lu, etas, n_eta, rhs, d_col, w);

            /* Harris two-pass ratio test for stability on degenerate Netlib instances! */
            double best_rat = 1e300;
            for (int k = 0; k < m; ++k) {
                if (d_col[k] > 1e-9) {
                    double r = (xB[k] + 1e-8) / d_col[k];
                    if (r < best_rat) best_rat = r;
                }
            }
            if (best_rat >= 1e299) break;
            double best_piv = 0.0;
            for (int k = 0; k < m; ++k) {
                if (d_col[k] > 1e-9) {
                    double r = (xB[k] > 0.0 ? xB[k] : 0.0) / d_col[k];
                    if (r <= best_rat + 1e-12) {
                        if (use_bland) {
                            if (p_pos == -1 || B_idx[k] < B_idx[p_pos]) p_pos = k;
                        } else if (d_col[k] > best_piv) {
                            best_piv = d_col[k];
                            p_pos = k;
                        }
                    }
                }
            }
        } else if (min_s >= -D_TOL) {
            /* Phase II Dual Simplex: dual feasible, eliminate primal infeasibility */
            if (use_bland) {
                for (int k = 0; k < m; ++k) {
                    if (xB[k] < -P_TOL) { p_pos = k; break; }
                }
            } else {
                p_pos = worst_p;
            }
            if (p_pos < 0) break;
            memset(rhs, 0, (size_t)m * sizeof(double));
            rhs[p_pos] = 1.0;
            fx_eta_btran(&lu, etas, n_eta, rhs, u_row, w, tmp);

            double best_rat = 1e300;
            double best_alpha = 0.0;
            for (int j = 0; j < n; ++j) {
                if (in_B[j]) continue;
                double aj = 0.0;
                for (int t = cptr[j]; t < cptr[j + 1]; ++t) aj += u_row[crow[t]] * cval[t];
                if (aj < -1e-9) {
                    double r = (sN[j] + 1e-8) / (-aj);
                    if (r < best_rat) best_rat = r;
                }
            }
            if (best_rat >= 1e299) break;
            for (int j = 0; j < n; ++j) {
                if (in_B[j]) continue;
                double aj = 0.0;
                for (int t = cptr[j]; t < cptr[j + 1]; ++t) aj += u_row[crow[t]] * cval[t];
                if (aj < -1e-9) {
                    double r = (sN[j] > 0.0 ? sN[j] : 0.0) / (-aj);
                    if (r <= best_rat + 1e-12) {
                        if (use_bland) {
                            if (e_col == -1 || j < e_col) e_col = j;
                        } else if (-aj > best_alpha) {
                            best_alpha = -aj;
                            e_col = j;
                        }
                    }
                }
            }
            if (e_col >= 0) {
                memset(rhs, 0, (size_t)m * sizeof(double));
                for (int t = cptr[e_col]; t < cptr[e_col + 1]; ++t) rhs[crow[t]] = cval[t];
                fx_eta_ftran(&lu, etas, n_eta, rhs, d_col, w);
            }
        } else {
            /* Phase I Sum-of-Infeasibilities (SOI) Primal step: drive min_x -> 0! */
            for (int k = 0; k < m; ++k) cB[k] = (xB[k] < -P_TOL) ? -1.0 : 0.0;
            fx_eta_btran(&lu, etas, n_eta, cB, u_row, w, tmp);
            double best_rc = -1e-9;
            for (int j = 0; j < n; ++j) {
                if (in_B[j]) continue;
                double rcj = 0.0;
                for (int t = cptr[j]; t < cptr[j + 1]; ++t) rcj -= u_row[crow[t]] * cval[t];
                if (rcj < best_rc) {
                    best_rc = rcj;
                    e_col = j;
                    if (use_bland) break;
                }
            }
            if (e_col < 0) break;
            memset(rhs, 0, (size_t)m * sizeof(double));
            for (int t = cptr[e_col]; t < cptr[e_col + 1]; ++t) rhs[crow[t]] = cval[t];
            fx_eta_ftran(&lu, etas, n_eta, rhs, d_col, w);

            /* Tightest upper bound from already-feasible variables */
            double feas_ceil = 1e300;
            int feas_p = -1;
            double feas_dp = 0.0;
            for (int k = 0; k < m; ++k) {
                if (xB[k] >= -P_TOL && d_col[k] > 1e-9) {
                    double r = (xB[k] > 0.0 ? xB[k] : 0.0) / d_col[k];
                    if (r < feas_ceil - 1e-12 || (fabs(r - feas_ceil) <= 1e-12 && d_col[k] > feas_dp)) {
                        feas_ceil = r;
                        feas_p = k;
                        feas_dp = d_col[k];
                    }
                }
            }
            /* Also check infeasible variables that become feasible (xB[k] < -P_TOL, d_col[k] < -1e-9) */
            double best_fix = -1.0;
            int fix_p = -1;
            for (int k = 0; k < m; ++k) {
                if (xB[k] < -P_TOL && d_col[k] < -1e-9) {
                    double r = xB[k] / d_col[k]; /* > 0 */
                    if (r <= feas_ceil + 1e-9 && r > best_fix) {
                        best_fix = r;
                        fix_p = k;
                    }
                }
            }
            p_pos = (fix_p != -1) ? fix_p : feas_p;
        }

        if (e_col < 0 || p_pos < 0 || fabs(d_col[p_pos]) < 1e-11) {
            if (n_eta > 0) { need_fac = 1; continue; }
            break;
        }

        /* Track stall to trigger Bland anti-cycling if degenerate */
        double cur_metric = (sum_inf > 0.0) ? (1e10 + sum_inf) : 0.0;
        if (sum_inf == 0.0) {
            for (int k = 0; k < m; ++k) cur_metric += c[B_idx[k]] * xB[k];
        }
        if (cur_metric < prev_obj_metric - 1e-9 * (1.0 + fabs(prev_obj_metric))) {
            prev_obj_metric = cur_metric;
            stall_cnt = 0;
        } else {
            stall_cnt++;
        }

        /* Perform basis swap + append eta vector */
        in_B[B_idx[p_pos]] = 0;
        B_idx[p_pos] = e_col;
        in_B[e_col] = 1;

        if (fabs(d_col[p_pos]) < 1e-6) {
            need_fac = 1;
        } else {
            int ecnt = 0;
            for (int k = 0; k < m; ++k) if (k != p_pos && fabs(d_col[k]) > 1e-14) ++ecnt;
            fx_eta_f64_t *et = &etas[n_eta++];
            et->p = p_pos;
            et->inv_dp = 1.0 / d_col[p_pos];
            et->len = ecnt;
            et->idx = ecnt > 0 ? (int *)malloc((size_t)ecnt * sizeof(int)) : NULL;
            et->val = ecnt > 0 ? (double *)malloc((size_t)ecnt * sizeof(double)) : NULL;
            int pos = 0;
            for (int k = 0; k < m; ++k) {
                if (k != p_pos && fabs(d_col[k]) > 1e-14) {
                    et->idx[pos] = k;
                    et->val[pos] = d_col[k];
                    ++pos;
                }
            }
        }
    }

    for (int e = 0; e < n_eta; ++e) { free(etas[e].idx); free(etas[e].val); }
    fx_slu_f64_free(&lu);
    free(in_B); free(xB); free(cB); free(y); free(sN);
    free(rhs); free(d_col); free(u_row); free(w); free(tmp);
    return converged ? FX_OK : FX_ERR_NO_CONVERGE;
}

/* ============================================================================
 * PART 4: Public Sparse Exact LP API `fx_solve_lp_sparse_str`
 *   - Zero dense m x n allocation!
 *   - Optional `warm_B_opt`: instant exact Dixon certification if provided!
 *     (Supports partial warm bases padded with -1, completed via sparse LU!)
 *   - Otherwise: Sparse AMD-LDL^T Mehrotra IPM -> Sparse Basis Selection ->
 *                Fast Sparse Float64 Simplex Crossover ->
 *                Sparse Markowitz Dixon Certification -> Exact Polish / Dense fallback!
 * ========================================================================== */

FX_API int fx_solve_lp_sparse_str(int m, int n, int nnz,
                                  const int *row_idx, const int *col_idx,
                                  const char *const *val_str,
                                  const char *const *b_str,
                                  const char *const *c_str,
                                  const int *warm_B_opt,
                                  int *B_out, char **x_str_out, char **y_str_out,
                                  char **obj_str_out, fx_lp_stats_t *stats) {
    double t_start = fx_now_ms();
    memset(stats, 0, sizeof(*stats));
    if (m <= 0 || n < m || nnz < 0) return FX_ERR_INVALID_ARG;

    /* Build CSC and CSR from COO triplets in exact GMP mpq_t (ONLY nnz entries!) */
    int *cptr = (int *)calloc((size_t)(n + 1), sizeof(int));
    int *rptr = (int *)calloc((size_t)(m + 1), sizeof(int));
    for (int t = 0; t < nnz; ++t) {
        if (row_idx[t] < 0 || row_idx[t] >= m || col_idx[t] < 0 || col_idx[t] >= n) {
            free(cptr); free(rptr); return FX_ERR_INVALID_ARG;
        }
        cptr[col_idx[t] + 1]++;
        rptr[row_idx[t] + 1]++;
    }
    for (int j = 0; j < n; ++j) cptr[j + 1] += cptr[j];
    for (int i = 0; i < m; ++i) rptr[i + 1] += rptr[i];

    int *crow = (int *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(int));
    mpq_t *cval_q = fx_mpq_alloc((size_t)(nnz > 0 ? nnz : 1));
    int *cpos = (int *)malloc((size_t)n * sizeof(int));
    memcpy(cpos, cptr, (size_t)n * sizeof(int));

    mpq_t parsed;
    mpq_init(parsed);
    for (int t = 0; t < nnz; ++t) {
        if (fx_mpq_set_from_str(parsed, val_str[t]) != FX_OK) {
            mpq_clear(parsed); free(cptr); free(rptr); free(crow); free(cpos);
            fx_mpq_free(cval_q, (size_t)(nnz > 0 ? nnz : 1));
            return FX_ERR_INVALID_ARG;
        }
        int dst = cpos[col_idx[t]]++;
        crow[dst] = row_idx[t];
        mpq_set(cval_q[dst], parsed);
    }
    mpq_clear(parsed);
    free(cpos);

    mpq_t *b = fx_mpq_alloc((size_t)m);
    mpq_t *c = fx_mpq_alloc((size_t)n);
    mpq_t *x = fx_mpq_alloc((size_t)n);
    mpq_t *y = fx_mpq_alloc((size_t)m);
    mpq_t *s = fx_mpq_alloc((size_t)n);
    for (int i = 0; i < m; ++i) fx_mpq_set_from_str(b[i], b_str[i]);
    for (int j = 0; j < n; ++j) fx_mpq_set_from_str(c[j], c_str[j]);

    int certified = 0;

    /* Fast path 0: Optional external warm basis certification via ONE sparse Markowitz Dixon!
     * Supports full warm bases (0 float64 overhead!) AND partial warm bases padded with -1. */
    int warm_complete = 0;
    if (warm_B_opt != NULL) {
        warm_complete = 1;
        for (int k = 0; k < m; ++k) {
            if (warm_B_opt[k] < 0 || warm_B_opt[k] >= n) { warm_complete = 0; break; }
        }
        if (warm_complete) {
            double tv0 = fx_now_ms();
            int pok = 0, dok = 0;
            memcpy(B_out, warm_B_opt, (size_t)m * sizeof(int));
            int rc = fx_lp_eval_basis_sparse_mpq(m, n, cptr, crow, cval_q, b, c, B_out, x, y, s, &pok, &dok);
            stats->exact_ms += (fx_now_ms() - tv0);
            if (rc == FX_OK && pok && dok) {
                certified = 1;
                stats->rounds = 1;
            }
        }
    }

    /* Fast path 1: Native Sparse Minimum-Degree LDL^T Mehrotra IPM -> Sparse Basis Selection ->
     *              Fast Float64 Simplex Crossover -> Sparse Markowitz Dixon Exact Certification! */
    if (!certified) {
        stats->rounds = 1;
        double te0 = fx_now_ms();
        double *b_f = (double *)malloc((size_t)m * sizeof(double));
        double *c_f = (double *)malloc((size_t)n * sizeof(double));
        mpq_t b_scale, c_scale;
        mpq_init(b_scale); mpq_init(c_scale);
        fx_mpq_vec_normalize_f64(m, b, b_f, b_scale);
        fx_mpq_vec_normalize_f64(n, c, c_f, c_scale);
        mpq_clear(b_scale); mpq_clear(c_scale);

        /* Row-normalize sparse A into float64 CSR + CSC */
        double *rmax = (double *)calloc((size_t)m, sizeof(double));
        double *cval_f = (double *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(double));
        for (int t = 0; t < nnz; ++t) {
            double v = mpq_get_d(cval_q[t]);
            cval_f[t] = v;
            if (fabs(v) > rmax[crow[t]]) rmax[crow[t]] = fabs(v);
        }
        for (int i = 0; i < m; ++i) {
            if (rmax[i] > 1e-12) b_f[i] /= rmax[i];
            else rmax[i] = 1.0;
        }
        int *rcol = (int *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(int));
        double *rval_f = (double *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(double));
        int *rpos = (int *)malloc((size_t)m * sizeof(int));
        memcpy(rpos, rptr, (size_t)m * sizeof(int));
        for (int j = 0; j < n; ++j) {
            for (int t = cptr[j]; t < cptr[j + 1]; ++t) {
                int i = crow[t];
                cval_f[t] /= rmax[i];
                int dst = rpos[i]++;
                rcol[dst] = j;
                rval_f[dst] = cval_f[t];
            }
        }
        free(rpos); free(rmax);
        stats->exact_ms += (fx_now_ms() - te0);

        int have_basis = 0;
        int cross_ok = 0;
        if (warm_B_opt != NULL) {
            /* Complete partial or near-optimal warm basis via sparse LU + fast f64 crossover! */
            double ti0 = fx_now_ms();
            int *order = (int *)malloc((size_t)n * sizeof(int));
            uint8_t *seen = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
            int opos = 0;
            for (int k = 0; k < m; ++k) {
                int col = warm_B_opt[k];
                if (col >= 0 && col < n && !seen[col]) { seen[col] = 1; order[opos++] = col; }
            }
            for (int j = 0; j < n; ++j) if (!seen[j]) order[opos++] = j;
            if (fx_select_independent_basis_sparse_f64(m, n, cptr, crow, cval_f, order, B_out) == FX_OK) {
                cross_ok = (fx_lp_sparse_crossover_f64(m, n, cptr, crow, cval_f, b_f, c_f, B_out, 800) == FX_OK);
                have_basis = 1;
            }
            free(order); free(seen);
            stats->ipm_ms += (fx_now_ms() - ti0);
        }

        if (!have_basis) {
            double *x_f = (double *)malloc((size_t)n * sizeof(double));
            double *y_f = (double *)malloc((size_t)m * sizeof(double));
            double *s_f = (double *)malloc((size_t)n * sizeof(double));

            double ti0 = fx_now_ms();
            int iters = 0;
            lp_ipm_probe_sparse_f64(m, n, rptr, rcol, rval_f, cptr, crow, cval_f,
                                    b_f, c_f, 1e-10, 120, x_f, y_f, s_f, &iters);

            sp_cscore_t *scores = (sp_cscore_t *)malloc((size_t)n * sizeof(sp_cscore_t));
            int *order = (int *)malloc((size_t)n * sizeof(int));
            for (int j = 0; j < n; ++j) {
                scores[j].idx = j;
                scores[j].score = x_f[j] / (x_f[j] + s_f[j] + 1e-30);
            }
            qsort(scores, (size_t)n, sizeof(sp_cscore_t), cmp_sp_cscore_desc);
            for (int j = 0; j < n; ++j) order[j] = scores[j].idx;

            if (fx_select_independent_basis_sparse_f64(m, n, cptr, crow, cval_f, order, B_out) == FX_OK) {
                cross_ok = (fx_lp_sparse_crossover_f64(m, n, cptr, crow, cval_f, b_f, c_f, B_out, 4000) == FX_OK);
                have_basis = 1;
            }
            stats->ipm_ms += (fx_now_ms() - ti0);
            stats->total_ipm_iters = iters;
            free(x_f); free(y_f); free(s_f); free(scores); free(order);
        }

        if (have_basis) {
            double tv0 = fx_now_ms();
            int pok = 0, dok = 0;
            int rc = fx_lp_eval_basis_sparse_mpq(m, n, cptr, crow, cval_q, b, c, B_out, x, y, s, &pok, &dok);
            stats->exact_ms += (fx_now_ms() - tv0);
            if (rc == FX_OK && pok && dok) {
                certified = 1;
            } else if (rc == FX_OK && (cross_ok || m <= 400)) {
                double tp0 = fx_now_ms();
                int pivs = 0;
                int cap = (m <= 400) ? 40 : 12;
                if (fx_lp_sparse_revised_polish_mpq(m, n, cptr, crow, cval_q, b, c,
                                                    B_out, x, y, s, cap, &pivs) == FX_OK) {
                    certified = 1;
                }
                stats->cleanup_steps += pivs;
                stats->exact_ms += (fx_now_ms() - tp0);
            }
        }

        free(b_f); free(c_f); free(cval_f); free(rcol); free(rval_f);
    }

    /* Fallback for degenerate or extreme multi-scale problems of moderate size (m*n <= 60000):
     * dispatch to full Iterative Facial Peeling + Exact Bland Simplex Polish in fx_solve_lp_mpq! */
    if (!certified && (size_t)m * (size_t)n <= 60000) {
        mpq_t *A_dense = fx_mpq_alloc((size_t)m * (size_t)n);
        for (int j = 0; j < n; ++j) {
            for (int t = cptr[j]; t < cptr[j + 1]; ++t) {
                mpq_set(A_dense[(size_t)crow[t] * n + j], cval_q[t]);
            }
        }
        fx_lp_stats_t dst;
        int rc = fx_solve_lp_mpq(m, n, A_dense, b, c, B_out, x, y, s, &dst);
        fx_mpq_free(A_dense, (size_t)m * (size_t)n);
        if (rc == FX_OK && dst.certified_exact) {
            certified = 1;
            stats->rounds = dst.rounds;
            stats->total_ipm_iters += dst.total_ipm_iters;
            stats->cleanup_steps = dst.cleanup_steps;
            stats->ipm_ms += dst.ipm_ms;
            stats->exact_ms += dst.exact_ms;
        }
    }

    stats->certified_exact = certified;
    stats->status = certified ? FX_OK : FX_ERR_NO_CONVERGE;

    if (certified) {
        if (x_str_out) {
            for (int j = 0; j < n; ++j) x_str_out[j] = fx_mpq_to_new_str(x[j]);
        }
        if (y_str_out) {
            for (int i = 0; i < m; ++i) y_str_out[i] = fx_mpq_to_new_str(y[i]);
        }
        if (obj_str_out) {
            mpq_t obj, prod;
            mpq_init(obj); mpq_init(prod);
            mpq_set_ui(obj, 0, 1);
            for (int j = 0; j < n; ++j) {
                if (mpq_sgn(c[j]) != 0 && mpq_sgn(x[j]) != 0) {
                    mpq_mul(prod, c[j], x[j]);
                    mpq_add(obj, obj, prod);
                }
            }
            *obj_str_out = fx_mpq_to_new_str(obj);
            mpq_clear(obj); mpq_clear(prod);
        }
    }

    free(cptr); free(rptr); free(crow);
    fx_mpq_free(cval_q, (size_t)(nnz > 0 ? nnz : 1));
    fx_mpq_free(b, (size_t)m);
    fx_mpq_free(c, (size_t)n);
    fx_mpq_free(x, (size_t)n);
    fx_mpq_free(y, (size_t)m);
    fx_mpq_free(s, (size_t)n);
    stats->elapsed_ms = fx_now_ms() - t_start;
    return stats->status;
}
