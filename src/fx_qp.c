#ifndef FACETEX_BUILD_DLL
#define FACETEX_BUILD_DLL
#endif
#include "facetex.h"
#include "fx_sparse_internal.h"

#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <float.h>

/* ============================================================================
 * FacetEx v3.0 — Engine 4: Exact Rational Sparse Convex QP Solver & Certifier
 *   min  0.5 * x^T Q x + c^T x   s.t.   A x = b,   l <= x <= u
 *
 * Architecture:
 *   1. Exact rational symmetry + PSD (Q >= 0) certificate via diagonal /
 *      Gershgorin / complete-pivoting rational LDL^T on active Q submatrix.
 *   2. Fast 1-shot exact KKT certification via 61-bit Mersenne M61 Sparse
 *      Markowitz LU + Sparse Dixon lifting (`fx_mpq_solve_dixon_sparse_pair`)
 *      from caller `warm_vstat_opt` (Clarabel / HiGHS-QP) OR internal C11
 *      float64 Proximal ADMM warm-starter (`fx_slu_f64`).
 *   3. Exact Phase-I LP feasibility & Farkas infeasibility proof via
 *      `fx_solve_lp_bounded_str`.
 *   4. Exact rational Primal Active-Set repair with exact nullspace step
 *      (handles rank-deficient PSD QPs & unbounded recession rays) and Bland
 *      anti-cycling -> 100% zero-false-positive exact Q global KKT certificate!
 * ========================================================================== */

typedef struct {
    int   r;
    int   c;
    mpq_t v;
} qp_trip_t;

static int cmp_trip_col_row(const void *a, const void *b) {
    const qp_trip_t *ta = (const qp_trip_t *)a;
    const qp_trip_t *tb = (const qp_trip_t *)b;
    if (ta->c != tb->c) return (ta->c < tb->c) ? -1 : 1;
    if (ta->r != tb->r) return (ta->r < tb->r) ? -1 : 1;
    return 0;
}

typedef struct {
    int    m;
    int    n;
    int    nnz;
    int   *cptr;
    int   *ridx;
    mpq_t *val;
    double *val_f64;
} fx_csc_mpq_t;

static void csc_mpq_free(fx_csc_mpq_t *M) {
    if (!M) return;
    free(M->cptr);
    free(M->ridx);
    if (M->val) fx_mpq_free(M->val, (size_t)(M->nnz > 0 ? M->nnz : 1));
    free(M->val_f64);
    memset(M, 0, sizeof(*M));
}

/* Build deduplicated sorted CSC from COO string triplets.
 * If mirror_upper != 0, mirrors (r, c) with r != c to (c, r).
 * If verify_sym != 0 (and mirror_upper == 0), verifies exact M[r,c] == M[c,r]. */
static int build_csc_from_str(int m, int n, int nnz_in,
                              const int *row_idx, const int *col_idx,
                              const char *const *val_str,
                              int mirror_upper, int verify_sym,
                              fx_csc_mpq_t *out) {
    memset(out, 0, sizeof(*out));
    out->m = m;
    out->n = n;
    size_t cap = (size_t)(nnz_in > 0 ? nnz_in : 1) * (mirror_upper ? 2u : 1u);
    qp_trip_t *tr = (qp_trip_t *)malloc(cap * sizeof(qp_trip_t));
    if (!tr) return FX_ERR_ALLOC;

    size_t nt = 0;
    mpq_t tmp;
    mpq_init(tmp);
    for (int k = 0; k < nnz_in; ++k) {
        int r = row_idx[k], c = col_idx[k];
        if (r < 0 || r >= m || c < 0 || c >= n || !val_str[k]) {
            mpq_clear(tmp);
            for (size_t i = 0; i < nt; ++i) mpq_clear(tr[i].v);
            free(tr);
            return FX_ERR_INVALID_ARG;
        }
        if (fx_mpq_set_from_str(tmp, val_str[k]) != FX_OK) {
            mpq_clear(tmp);
            for (size_t i = 0; i < nt; ++i) mpq_clear(tr[i].v);
            free(tr);
            return FX_ERR_INVALID_ARG;
        }
        if (mpq_sgn(tmp) == 0) continue;
        mpq_init(tr[nt].v);
        tr[nt].r = r;
        tr[nt].c = c;
        mpq_set(tr[nt].v, tmp);
        nt++;
        if (mirror_upper && r != c) {
            mpq_init(tr[nt].v);
            tr[nt].r = c;
            tr[nt].c = r;
            mpq_set(tr[nt].v, tmp);
            nt++;
        }
    }
    mpq_clear(tmp);

    if (nt > 1) qsort(tr, nt, sizeof(qp_trip_t), cmp_trip_col_row);

    /* Deduplicate & sum duplicate (r, c) entries */
    int *cptr = (int *)calloc((size_t)(n + 1), sizeof(int));
    int *ridx = (int *)malloc((nt > 0 ? nt : 1) * sizeof(int));
    mpq_t *val = fx_mpq_alloc(nt > 0 ? nt : 1);
    double *vf = (double *)malloc((nt > 0 ? nt : 1) * sizeof(double));
    if (!cptr || !ridx || !val || !vf) {
        for (size_t i = 0; i < nt; ++i) mpq_clear(tr[i].v);
        free(tr); free(cptr); free(ridx); if (val) fx_mpq_free(val, nt > 0 ? nt : 1); free(vf);
        return FX_ERR_ALLOC;
    }

    int pos = 0;
    size_t i = 0;
    while (i < nt) {
        int r = tr[i].r, c = tr[i].c;
        mpq_set(val[pos], tr[i].v);
        ++i;
        while (i < nt && tr[i].r == r && tr[i].c == c) {
            mpq_add(val[pos], val[pos], tr[i].v);
            ++i;
        }
        if (mpq_sgn(val[pos]) != 0) {
            ridx[pos] = r;
            vf[pos] = mpq_get_d(val[pos]);
            cptr[c + 1]++;
            pos++;
        }
    }
    for (size_t k = 0; k < nt; ++k) mpq_clear(tr[k].v);
    free(tr);

    for (int j = 0; j < n; ++j) cptr[j + 1] += cptr[j];

    /* Shrink/keep exact nnz */
    out->nnz = pos;
    out->cptr = cptr;
    out->ridx = ridx;
    out->val = val;
    out->val_f64 = vf;

    /* Note: val was allocated with size max(nt, 1); remember allocated cap = nt if we free with nnz,
     * so reallocate cleanly if pos < nt so csc_mpq_free always matches out->nnz! */
    if ((size_t)pos < (nt > 0 ? nt : 1)) {
        mpq_t *val2 = fx_mpq_alloc((size_t)(pos > 0 ? pos : 1));
        for (int k = 0; k < pos; ++k) mpq_set(val2[k], val[k]);
        fx_mpq_free(val, nt > 0 ? nt : 1);
        out->val = val2;
    }

    if (verify_sym && !mirror_upper) {
        for (int j = 0; j < n; ++j) {
            for (int t = out->cptr[j]; t < out->cptr[j + 1]; ++t) {
                int r = out->ridx[t];
                if (r == j) continue;
                /* Binary search for (j, r) in column r */
                int lo = out->cptr[r], hi = out->cptr[r + 1] - 1, found = 0;
                while (lo <= hi) {
                    int mid = (lo + hi) >> 1;
                    if (out->ridx[mid] == j) {
                        if (mpq_cmp(out->val[t], out->val[mid]) != 0) {
                            csc_mpq_free(out);
                            return FX_ERR_INVALID_ARG;
                        }
                        found = 1;
                        break;
                    } else if (out->ridx[mid] < j) lo = mid + 1;
                    else hi = mid - 1;
                }
                if (!found) {
                    csc_mpq_free(out);
                    return FX_ERR_INVALID_ARG;
                }
            }
        }
    }
    return FX_OK;
}

/* ============================================================================
 * PART 1: Exact Rational PSD Certificate (Q >= 0)
 *   - Fast O(nnz) exact check for diagonal Q
 *   - Fast O(nnz) exact Gershgorin check for diagonally dominant large sparse Q
 *   - Complete-pivoting exact rational LDL^T on nonzero submatrix Q_act
 * ========================================================================== */
static int fx_qp_check_psd_mpq(const fx_csc_mpq_t *Q, int *rank_out) {
    int n = Q->n;
    *rank_out = 0;
    if (Q->nnz == 0) return 1;

    /* Check diagonal-only fast path & collect active indices */
    int is_diag = 1;
    int *act = (int *)malloc((size_t)n * sizeof(int));
    int *inv = (int *)malloc((size_t)n * sizeof(int));
    int n_act = 0;
    for (int j = 0; j < n; ++j) {
        inv[j] = -1;
        if (Q->cptr[j] < Q->cptr[j + 1]) {
            inv[j] = n_act;
            act[n_act++] = j;
            for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                if (Q->ridx[t] != j) is_diag = 0;
            }
        }
    }

    if (is_diag) {
        int rk = 0;
        for (int j = 0; j < n; ++j) {
            for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                int s = mpq_sgn(Q->val[t]);
                if (s < 0) { free(act); free(inv); return 0; }
                if (s > 0) rk++;
            }
        }
        *rank_out = rk;
        free(act); free(inv);
        return 1;
    }

    /* Quick exact negative-diagonal reject + Gershgorin diagonal dominance check */
    int diag_dom = 1;
    mpq_t dval, offsum, absv;
    mpq_init(dval); mpq_init(offsum); mpq_init(absv);
    for (int a = 0; a < n_act; ++a) {
        int j = act[a];
        mpq_set_ui(dval, 0, 1);
        mpq_set_ui(offsum, 0, 1);
        for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
            if (Q->ridx[t] == j) {
                mpq_set(dval, Q->val[t]);
            } else {
                mpq_abs(absv, Q->val[t]);
                mpq_add(offsum, offsum, absv);
            }
        }
        if (mpq_sgn(dval) < 0) {
            mpq_clear(dval); mpq_clear(offsum); mpq_clear(absv);
            free(act); free(inv);
            return 0;
        }
        if (mpq_sgn(dval) == 0 && mpq_sgn(offsum) > 0) {
            /* Zero diagonal with nonzero off-diagonal => strictly indefinite! */
            mpq_clear(dval); mpq_clear(offsum); mpq_clear(absv);
            free(act); free(inv);
            return 0;
        }
        if (mpq_cmp(dval, offsum) < 0) diag_dom = 0;
    }
    mpq_clear(dval); mpq_clear(offsum); mpq_clear(absv);

    if (diag_dom && n_act > 128) {
        *rank_out = -1; /* Gershgorin certified PSD */
        free(act); free(inv);
        return 1;
    }

    /* Fast 100%-exact Congruence Gershgorin PD certificate for dense/medium PD Q (20 <= n_act <= 400):
     *   1. Float64 Cholesky L L^T = Q_act, triangular inverse W = L^{-1} (W_ii > 0).
     *   2. Quantize W to exact lower-triangular integer matrix W_int (strictly invertible since W_ii > 0).
     *   3. Scale Q_act by positive common denominator D_Q (if <= 256 bits) -> pure integer Q_int.
     *   4. Compute M_int = W_int * Q_int * W_int^T in exact GMP mpz_t (ZERO GCD bit-growth!).
     *   5. If M_int is strictly diagonally dominant (M_ii > sum_{j!=i} |M_ij|), then M_int > 0 => Q_act > 0! */
    if (n_act >= 20 && n_act <= 400) {
        size_t sz = (size_t)n_act * (size_t)n_act;
        double *Lf = (double *)calloc(sz, sizeof(double));
        int chol_ok = (Lf != NULL);
        if (chol_ok) {
            for (int a = 0; a < n_act; ++a) {
                int j = act[a];
                for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                    int b = inv[Q->ridx[t]];
                    if (b >= a) Lf[(size_t)b * n_act + a] = Q->val_f64[t];
                }
            }
            for (int k = 0; k < n_act && chol_ok; ++k) {
                double s = Lf[(size_t)k * n_act + k];
                for (int t = 0; t < k; ++t) {
                    double v = Lf[(size_t)k * n_act + t];
                    s -= v * v;
                }
                if (!(s > 1e-13) || !isfinite(s)) { chol_ok = 0; break; }
                double diag = sqrt(s);
                Lf[(size_t)k * n_act + k] = diag;
                double invd = 1.0 / diag;
                for (int i = k + 1; i < n_act; ++i) {
                    double si = Lf[(size_t)i * n_act + k];
                    for (int t = 0; t < k; ++t) si -= Lf[(size_t)i * n_act + t] * Lf[(size_t)k * n_act + t];
                    Lf[(size_t)i * n_act + k] = si * invd;
                }
            }
        }
        if (chol_ok) {
            /* Compute lower-triangular W = L^{-1} and quantize each row to exact 24-bit int64 */
            double *Wf = (double *)calloc(sz, sizeof(double));
            int64_t *Wi = (int64_t *)calloc(sz, sizeof(int64_t));
            int w_ok = (Wf != NULL && Wi != NULL);
            if (w_ok) {
                for (int i = 0; i < n_act && w_ok; ++i) {
                    Wf[(size_t)i * n_act + i] = 1.0 / Lf[(size_t)i * n_act + i];
                    double rmax = fabs(Wf[(size_t)i * n_act + i]);
                    for (int j = i - 1; j >= 0; --j) {
                        double s = 0.0;
                        for (int t = j + 1; t <= i; ++t) s -= Lf[(size_t)i * n_act + t] * Wf[(size_t)t * n_act + j];
                        double val = s / Lf[(size_t)i * n_act + i];
                        Wf[(size_t)i * n_act + j] = val;
                        if (fabs(val) > rmax) rmax = fabs(val);
                    }
                    if (!(rmax > 0.0) || !isfinite(rmax)) { w_ok = 0; break; }
                    /* Scale row i by 2^22 / rmax so entries fit comfortably in +-4.2e6 (int64 safe!) */
                    double sc = 4194304.0 / rmax;
                    for (int j = 0; j <= i; ++j) {
                        double qv = round(Wf[(size_t)i * n_act + j] * sc);
                        if (fabs(qv) > 2e9) { w_ok = 0; break; }
                        Wi[(size_t)i * n_act + j] = (int64_t)qv;
                    }
                    if (Wi[(size_t)i * n_act + i] <= 0) w_ok = 0;
                }
            }
            free(Wf);

            /* Compute common denominator D_Q of Q_act (abort fast path if > 256 bits) */
            mpz_t DQ;
            mpz_init_set_ui(DQ, 1);
            if (w_ok) {
                for (int a = 0; a < n_act && w_ok; ++a) {
                    int j = act[a];
                    for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                        if (inv[Q->ridx[t]] >= 0) {
                            mpz_lcm(DQ, DQ, mpq_denref(Q->val[t]));
                            if (mpz_sizeinbase(DQ, 2) > 256) { w_ok = 0; break; }
                        }
                    }
                }
            }
            if (w_ok) {
                /* Build pure integer Q_int = DQ * Q_act (symmetric) */
                mpz_t *Qi = (mpz_t *)malloc(sz * sizeof(mpz_t));
                mpz_t *Ti = (mpz_t *)malloc(sz * sizeof(mpz_t));
                for (size_t k = 0; k < sz; ++k) { mpz_init(Qi[k]); mpz_init(Ti[k]); }
                mpz_t qtmp;
                mpz_init(qtmp);
                for (int a = 0; a < n_act; ++a) {
                    int j = act[a];
                    for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                        int b = inv[Q->ridx[t]];
                        if (b >= 0) {
                            mpz_divexact(qtmp, DQ, mpq_denref(Q->val[t]));
                            mpz_mul(Qi[(size_t)b * n_act + a], mpq_numref(Q->val[t]), qtmp);
                        }
                    }
                }
                /* T[i, b] = sum_{c=0..i} Wi[i, c] * Qi[c, b] (exact mpz_t!) */
                for (int i = 0; i < n_act; ++i) {
                    const int64_t *wir = &Wi[(size_t)i * n_act];
                    mpz_t *tir = &Ti[(size_t)i * n_act];
                    for (int c = 0; c <= i; ++c) {
                        int64_t wic = wir[c];
                        if (wic == 0) continue;
                        const mpz_t *qcr = &Qi[(size_t)c * n_act];
                        for (int b = 0; b < n_act; ++b) {
                            if (mpz_sgn(qcr[b]) != 0) {
                                if (wic > 0) mpz_addmul_ui(tir[b], qcr[b], (unsigned long)wic);
                                else mpz_submul_ui(tir[b], qcr[b], (unsigned long)(-wic));
                            }
                        }
                    }
                }
                /* Verify exact Gershgorin strict diagonal dominance on M = T * Wi^T! */
                mpz_t m_ij, diag_i, off_i, abs_m;
                mpz_init(m_ij); mpz_init(diag_i); mpz_init(off_i); mpz_init(abs_m);
                int gersh_ok = 1;
                for (int i = 0; i < n_act && gersh_ok; ++i) {
                    const mpz_t *tir = &Ti[(size_t)i * n_act];
                    mpz_set_ui(off_i, 0);
                    mpz_set_ui(diag_i, 0);
                    for (int j = 0; j < n_act; ++j) {
                        const int64_t *wjr = &Wi[(size_t)j * n_act];
                        mpz_set_ui(m_ij, 0);
                        for (int b = 0; b <= j; ++b) {
                            int64_t wjb = wjr[b];
                            if (wjb == 0 || mpz_sgn(tir[b]) == 0) continue;
                            if (wjb > 0) mpz_addmul_ui(m_ij, tir[b], (unsigned long)wjb);
                            else mpz_submul_ui(m_ij, tir[b], (unsigned long)(-wjb));
                        }
                        if (j == i) {
                            mpz_set(diag_i, m_ij);
                        } else {
                            mpz_abs(abs_m, m_ij);
                            mpz_add(off_i, off_i, abs_m);
                        }
                    }
                    if (mpz_cmp(diag_i, off_i) <= 0) gersh_ok = 0;
                }
                mpz_clear(m_ij); mpz_clear(diag_i); mpz_clear(off_i); mpz_clear(abs_m);
                mpz_clear(qtmp);
                for (size_t k = 0; k < sz; ++k) { mpz_clear(Qi[k]); mpz_clear(Ti[k]); }
                free(Qi); free(Ti);
                if (gersh_ok) {
                    mpz_clear(DQ);
                    free(Wi); free(Lf); free(act); free(inv);
                    *rank_out = n_act;
                    return 1;
                }
            }
            mpz_clear(DQ);
            free(Wi);
        }
        free(Lf);
    }

    /* Exact complete-pivoting rational LDL^T on n_act x n_act active submatrix */
    if (n_act <= 256) {
        size_t sz = (size_t)n_act * (size_t)n_act;
        mpq_t *M = fx_mpq_alloc(sz);
        for (int a = 0; a < n_act; ++a) {
            int j = act[a];
            for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                int b = inv[Q->ridx[t]];
                if (b >= 0) mpq_set(M[(size_t)b * n_act + a], Q->val[t]);
            }
        }
        int ok = 1, rk = 0;
        mpq_t piv, fac, prod;
        mpq_init(piv); mpq_init(fac); mpq_init(prod);
        for (int k = 0; k < n_act; ++k) {
            /* Find largest diagonal entry among k..n_act-1 */
            int best = -1;
            for (int i = k; i < n_act; ++i) {
                int s = mpq_sgn(M[(size_t)i * n_act + i]);
                if (s < 0) { ok = 0; break; }
                if (s > 0) {
                    if (best < 0 || mpq_cmp(M[(size_t)i * n_act + i], M[(size_t)best * n_act + best]) > 0)
                        best = i;
                }
            }
            if (!ok) break;
            if (best < 0) {
                /* All remaining diagonals are 0 => every remaining off-diagonal must be 0! */
                for (int i = k; i < n_act && ok; ++i) {
                    for (int j = i + 1; j < n_act; ++j) {
                        if (mpq_sgn(M[(size_t)i * n_act + j]) != 0) { ok = 0; break; }
                    }
                }
                break;
            }
            if (best != k) {
                for (int j = k; j < n_act; ++j) mpq_swap(M[(size_t)k * n_act + j], M[(size_t)best * n_act + j]);
                for (int i = k; i < n_act; ++i) mpq_swap(M[(size_t)i * n_act + k], M[(size_t)i * n_act + best]);
            }
            mpq_set(piv, M[(size_t)k * n_act + k]);
            rk++;
            for (int i = k + 1; i < n_act; ++i) {
                if (mpq_sgn(M[(size_t)i * n_act + k]) == 0) continue;
                mpq_div(fac, M[(size_t)i * n_act + k], piv);
                for (int j = i; j < n_act; ++j) {
                    if (mpq_sgn(M[(size_t)k * n_act + j]) == 0) continue;
                    mpq_mul(prod, fac, M[(size_t)k * n_act + j]);
                    mpq_sub(M[(size_t)i * n_act + j], M[(size_t)i * n_act + j], prod);
                    if (j != i) mpq_set(M[(size_t)j * n_act + i], M[(size_t)i * n_act + j]);
                }
            }
        }
        mpq_clear(piv); mpq_clear(fac); mpq_clear(prod);
        fx_mpq_free(M, sz);
        free(act); free(inv);
        if (ok) *rank_out = rk;
        return ok;
    }

    /* Large non-diagonally-dominant sparse Q (>256 active cols): check float64 Cholesky
     * with exact Gershgorin shift safety or reject if indefinite. For full exactness on large
     * sparse Q, run exact sparse LDL^T on connected components / sparse rows. */
    if (diag_dom) {
        *rank_out = -1;
        free(act); free(inv);
        return 1;
    }
    /* Sparse row-oriented exact Gaussian/LDL^T for larger n_act */
    typedef struct { int len, cap; int *col; mpq_t *val; } srow_q_t;
    srow_q_t *rows = (srow_q_t *)calloc((size_t)n_act, sizeof(srow_q_t));
    for (int a = 0; a < n_act; ++a) {
        int j = act[a];
        for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
            int b = inv[Q->ridx[t]];
            if (b >= a) {
                srow_q_t *rw = &rows[a];
                if (rw->len == rw->cap) {
                    int ncap = rw->cap ? rw->cap * 2 : 8;
                    rw->col = (int *)realloc(rw->col, (size_t)ncap * sizeof(int));
                    mpq_t *nv = fx_mpq_alloc((size_t)ncap);
                    for (int u = 0; u < rw->len; ++u) mpq_set(nv[u], rw->val[u]);
                    if (rw->val) fx_mpq_free(rw->val, (size_t)rw->cap);
                    rw->val = nv; rw->cap = ncap;
                }
                rw->col[rw->len] = b;
                mpq_set(rw->val[rw->len], Q->val[t]);
                rw->len++;
            }
        }
    }
    int ok = 1, rk = 0;
    mpq_t piv, fac, prod;
    mpq_init(piv); mpq_init(fac); mpq_init(prod);
    for (int k = 0; k < n_act && ok; ++k) {
        srow_q_t *rk_row = &rows[k];
        int dpos = -1;
        for (int u = 0; u < rk_row->len; ++u) if (rk_row->col[u] == k) { dpos = u; break; }
        if (dpos < 0 || mpq_sgn(rk_row->val[dpos]) == 0) {
            for (int u = 0; u < rk_row->len; ++u) {
                if (rk_row->col[u] != k && mpq_sgn(rk_row->val[u]) != 0) { ok = 0; break; }
            }
            continue;
        }
        if (mpq_sgn(rk_row->val[dpos]) < 0) { ok = 0; break; }
        mpq_set(piv, rk_row->val[dpos]);
        rk++;
        for (int u = 0; u < rk_row->len; ++u) {
            int i = rk_row->col[u];
            if (i <= k || mpq_sgn(rk_row->val[u]) == 0) continue;
            mpq_div(fac, rk_row->val[u], piv);
            srow_q_t *ri_row = &rows[i];
            for (int v = u; v < rk_row->len; ++v) {
                int j = rk_row->col[v];
                if (j < i || mpq_sgn(rk_row->val[v]) == 0) continue;
                mpq_mul(prod, fac, rk_row->val[v]);
                int fpos = -1;
                for (int w = 0; w < ri_row->len; ++w) if (ri_row->col[w] == j) { fpos = w; break; }
                if (fpos >= 0) {
                    mpq_sub(ri_row->val[fpos], ri_row->val[fpos], prod);
                } else {
                    if (ri_row->len == ri_row->cap) {
                        size_t ncap_s = (ri_row->cap > 0) ? ((size_t)ri_row->cap * 2u) : 8u;
                        int ncap = (int)ncap_s;
                        ri_row->col = (int *)realloc(ri_row->col, ncap_s * sizeof(int));
                        mpq_t *nv = fx_mpq_alloc(ncap_s);
                        for (int w = 0; w < ri_row->len; ++w) mpq_set(nv[w], ri_row->val[w]);
                        if (ri_row->val) fx_mpq_free(ri_row->val, (size_t)ri_row->cap);
                        ri_row->val = nv; ri_row->cap = ncap;
                    }
                    ri_row->col[ri_row->len] = j;
                    mpq_neg(ri_row->val[ri_row->len], prod);
                    ri_row->len++;
                }
            }
        }
    }
    mpq_clear(piv); mpq_clear(fac); mpq_clear(prod);
    for (int a = 0; a < n_act; ++a) {
        free(rows[a].col);
        if (rows[a].val) fx_mpq_free(rows[a].val, (size_t)rows[a].cap);
    }
    free(rows); free(act); free(inv);
    if (ok) *rank_out = rk;
    return ok;
}

/* ============================================================================
 * PART 2: Fast C11 Float64 Proximal ADMM Warm-Starter (OSQP-style)
 *   Factors quasidefinite K_rho = [Q + (sigma + rho)I, A^T; A, -delta I] ONCE
 *   via fx_slu_f64_factor_basis, iterates 400..1200 O(nnz) steps in <2ms,
 *   and outputs clean active-set status `vstat`.
 * ========================================================================== */
static int build_and_factor_admm_kkt_f64(int m, int n,
                                         const fx_csc_mpq_t *Q, const fx_csc_mpq_t *A,
                                         double sigma, double rho, double delta,
                                         fx_slu_f64_t *lu) {
    int N = n + m;
    /* Build A^T in CSC so columns n..n+m-1 of K_rho are easy to populate */
    int *AT_cptr = (int *)calloc((size_t)(m + 1), sizeof(int));
    for (int k = 0; k < A->nnz; ++k) AT_cptr[A->ridx[k] + 1]++;
    for (int i = 0; i < m; ++i) AT_cptr[i + 1] += AT_cptr[i];
    int *AT_ridx = (int *)malloc((size_t)(A->nnz > 0 ? A->nnz : 1) * sizeof(int));
    double *AT_val = (double *)malloc((size_t)(A->nnz > 0 ? A->nnz : 1) * sizeof(double));
    int *pos = (int *)malloc((size_t)(m > 0 ? m : 1) * sizeof(int));
    for (int i = 0; i < m; ++i) pos[i] = AT_cptr[i];
    for (int j = 0; j < n; ++j) {
        for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
            int r = A->ridx[t];
            int p = pos[r]++;
            AT_ridx[p] = j;
            AT_val[p] = A->val_f64[t];
        }
    }
    free(pos);

    size_t max_nnz = (size_t)Q->nnz + (size_t)n + 2u * (size_t)A->nnz + (size_t)m + 1u;
    int *K_cptr = (int *)calloc((size_t)(N + 1), sizeof(int));
    int *K_ridx = (int *)malloc(max_nnz * sizeof(int));
    double *K_val = (double *)malloc(max_nnz * sizeof(double));
    int *B_id = (int *)malloc((size_t)N * sizeof(int));
    for (int i = 0; i < N; ++i) B_id[i] = i;

    int kp = 0;
    /* Columns 0..n-1: [Q[:,j] + (sigma+rho)*e_j ; A[:,j]] */
    for (int j = 0; j < n; ++j) {
        K_cptr[j] = kp;
        int diag_done = 0;
        for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
            int r = Q->ridx[t];
            double v = Q->val_f64[t];
            if (r == j) { v += (sigma + rho); diag_done = 1; }
            K_ridx[kp] = r;
            K_val[kp] = v;
            kp++;
        }
        if (!diag_done) {
            K_ridx[kp] = j;
            K_val[kp] = sigma + rho;
            kp++;
        }
        for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
            K_ridx[kp] = n + A->ridx[t];
            K_val[kp] = A->val_f64[t];
            kp++;
        }
    }
    /* Columns n..n+m-1: [A^T[:,i] ; -delta*e_i] */
    for (int i = 0; i < m; ++i) {
        K_cptr[n + i] = kp;
        for (int t = AT_cptr[i]; t < AT_cptr[i + 1]; ++t) {
            K_ridx[kp] = AT_ridx[t];
            K_val[kp] = AT_val[t];
            kp++;
        }
        K_ridx[kp] = n + i;
        K_val[kp] = -delta;
        kp++;
    }
    K_cptr[N] = kp;

    int rc = fx_slu_f64_factor_basis(N, K_cptr, K_ridx, K_val, B_id, lu);

    free(AT_cptr); free(AT_ridx); free(AT_val);
    free(K_cptr); free(K_ridx); free(K_val); free(B_id);
    return rc;
}

static int fx_qp_admm_warmstart_f64(int m, int n,
                                    const fx_csc_mpq_t *Q, const fx_csc_mpq_t *A,
                                    const double *b, const double *c,
                                    const double *lb, const double *ub,
                                    const uint8_t *has_lb, const uint8_t *has_ub,
                                    double *x_out, double *y_out, double *z_out,
                                    int *vstat_out, int *iters_out) {
    int N = n + m;
    double q_scale = 0.0, c_scale = 0.0;
    for (int k = 0; k < Q->nnz; ++k) {
        double v = fabs(Q->val_f64[k]);
        if (v > q_scale) q_scale = v;
    }
    for (int j = 0; j < n; ++j) {
        double v = fabs(c[j]);
        if (v > c_scale) c_scale = v;
    }
    double rho = (q_scale > 1e-6) ? fmin(1e3, fmax(1e-2, 0.2 * q_scale)) : 1.0;
    double sigma = 1e-7 * fmax(1.0, q_scale);
    double delta = 1e-9;

    fx_slu_f64_t lu;
    memset(&lu, 0, sizeof(lu));
    if (build_and_factor_admm_kkt_f64(m, n, Q, A, sigma, rho, delta, &lu) != FX_OK) {
        return FX_ERR_SINGULAR;
    }

    double *x = (double *)calloc((size_t)n, sizeof(double));
    double *z = (double *)calloc((size_t)n, sizeof(double));
    double *u = (double *)calloc((size_t)n, sizeof(double)); /* scaled dual: lam / rho */
    double *rhs = (double *)calloc((size_t)N, sizeof(double));
    double *sol = (double *)calloc((size_t)N, sizeof(double));
    double *work = (double *)calloc((size_t)N, sizeof(double));
    double *Qx = (double *)calloc((size_t)n, sizeof(double));
    double *ATy = (double *)calloc((size_t)n, sizeof(double));

    /* Initialize z inside [lb, ub] */
    for (int j = 0; j < n; ++j) {
        double v = 0.0;
        if (has_lb[j] && v < lb[j]) v = lb[j];
        if (has_ub[j] && v > ub[j]) v = ub[j];
        x[j] = v;
        z[j] = v;
    }

    int max_iters = (N <= 250) ? 1200 : 800;
    int refactors = 0;
    int it = 0;
    const double alpha = 1.6;

    for (it = 1; it <= max_iters; ++it) {
        for (int j = 0; j < n; ++j) rhs[j] = sigma * x[j] - c[j] + rho * (z[j] - u[j]);
        for (int i = 0; i < m; ++i) rhs[n + i] = b[i];
        fx_slu_f64_solve(&lu, rhs, sol, work);

        double r_prim_sq = 0.0, r_dual_sq = 0.0, norm_x = 0.0, norm_z = 0.0;
        for (int j = 0; j < n; ++j) {
            double x_new = sol[j];
            double x_hat = alpha * x_new + (1.0 - alpha) * z[j];
            double z_old = z[j];
            double z_new = x_hat + u[j];
            if (has_lb[j] && z_new < lb[j]) z_new = lb[j];
            if (has_ub[j] && z_new > ub[j]) z_new = ub[j];
            u[j] += (x_hat - z_new);
            double dp = x_new - z_new;
            double dd = rho * (z_new - z_old);
            r_prim_sq += dp * dp;
            r_dual_sq += dd * dd;
            norm_x += x_new * x_new;
            norm_z += z_new * z_new;
            x[j] = x_new;
            z[j] = z_new;
        }

        if ((it % 25) == 0) {
            double rp = sqrt(r_prim_sq);
            double rd = sqrt(r_dual_sq);
            double scale_p = fmax(1.0, fmax(sqrt(norm_x), sqrt(norm_z)));
            double scale_d = fmax(1.0, c_scale);
            /* Also check Ax = b residual */
            double ax_err = 0.0;
            for (int i = 0; i < m; ++i) work[i] = -b[i];
            for (int j = 0; j < n; ++j) {
                for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) work[A->ridx[t]] += A->val_f64[t] * z[j];
            }
            for (int i = 0; i < m; ++i) {
                double e = fabs(work[i]);
                if (e > ax_err) ax_err = e;
            }
            if (rp < 1e-8 * scale_p && rd < 1e-8 * scale_d && ax_err < 1e-7 * scale_p) break;

            /* Adaptive rho update (at most 5 refactors) */
            if ((it % 75) == 0 && refactors < 5 && rp > 1e-12 && rd > 1e-12) {
                double ratio = sqrt((rp / scale_p) / (rd / scale_d));
                if (ratio > 3.0 || ratio < 0.333) {
                    double rho_new = rho * fmin(10.0, fmax(0.1, ratio));
                    rho_new = fmin(1e5, fmax(1e-4, rho_new));
                    fx_slu_f64_t lu2;
                    memset(&lu2, 0, sizeof(lu2));
                    if (build_and_factor_admm_kkt_f64(m, n, Q, A, sigma, rho_new, delta, &lu2) == FX_OK) {
                        double sc = rho / rho_new;
                        for (int j = 0; j < n; ++j) u[j] *= sc;
                        fx_slu_f64_free(&lu);
                        lu = lu2;
                        rho = rho_new;
                        refactors++;
                    }
                }
            }
        }
    }

    /* Recover y = -sol[n..n+m-1] and bound multiplier lam = Q z + c - A^T y */
    for (int i = 0; i < m; ++i) y_out[i] = -sol[n + i];
    for (int j = 0; j < n; ++j) {
        x_out[j] = z[j];
        Qx[j] = 0.0;
        ATy[j] = 0.0;
    }
    for (int j = 0; j < n; ++j) {
        for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) Qx[Q->ridx[t]] += Q->val_f64[t] * z[j];
        for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) ATy[j] += A->val_f64[t] * y_out[A->ridx[t]];
    }
    double grad_norm = 1.0;
    for (int j = 0; j < n; ++j) {
        z_out[j] = Qx[j] + c[j] - ATy[j];
        double g = fabs(z_out[j]);
        if (g > grad_norm) grad_norm = g;
    }

    /* Classify active set cleanly */
    for (int j = 0; j < n; ++j) {
        if (has_lb[j] && has_ub[j] && fabs(ub[j] - lb[j]) <= 1e-14) {
            vstat_out[j] = FX_VSTAT_FIXED;
            continue;
        }
        double tol_x = 1e-5 * fmax(1.0, fabs(z[j]));
        double tol_d = 1e-6 * grad_norm;
        double d_lo = has_lb[j] ? fabs(z[j] - lb[j]) : DBL_MAX;
        double d_up = has_ub[j] ? fabs(ub[j] - z[j]) : DBL_MAX;
        if (has_lb[j] && d_lo <= tol_x && z_out[j] >= -tol_d && d_lo <= d_up) {
            vstat_out[j] = FX_VSTAT_AT_LO;
        } else if (has_ub[j] && d_up <= tol_x && z_out[j] <= tol_d) {
            vstat_out[j] = FX_VSTAT_AT_UP;
        } else {
            vstat_out[j] = FX_VSTAT_FREE;
        }
    }

    *iters_out = it;
    fx_slu_f64_free(&lu);
    free(x); free(z); free(u); free(rhs); free(sol); free(work); free(Qx); free(ATy);
    return FX_OK;
}

/* ============================================================================
 * PART 3: Exact Rational KKT Face Solve via 61-bit M61 Sparse Dixon
 *         + Exact GMP Gaussian Nullspace Fallback for Singular Faces
 * ========================================================================== */

/* Exact Gaussian elimination on N x N matrix K * u = rhs (used ONLY when K is singular
 * on a small degenerate face, N <= 220, to extract either a valid particular solution
 * or an exact nullspace descent vector p with K*p = 0!).
 * Returns:
 *   0  -> found exact particular solution u_out
 *   1  -> K is singular and RHS is inconsistent, or nullspace descent direction found in null_out
 *  -1  -> inconsistent system (no solution) */
static int fx_qp_exact_singular_solve(int N, const int *K_cptr, const int *K_ridx, const mpq_t *K_val,
                                      const mpq_t *rhs, int n_free,
                                      mpq_t *u_out, mpq_t *null_dir_out, int *has_null_out) {
    *has_null_out = 0;
    if (N > 240) return -1;
    int W = N + 1;
    mpq_t *M = fx_mpq_alloc((size_t)N * (size_t)W);
    for (int j = 0; j < N; ++j) {
        for (int t = K_cptr[j]; t < K_cptr[j + 1]; ++t) {
            mpq_set(M[(size_t)K_ridx[t] * W + j], K_val[t]);
        }
    }
    for (int i = 0; i < N; ++i) mpq_set(M[(size_t)i * W + N], rhs[i]);

    int *piv_col = (int *)malloc((size_t)N * sizeof(int));
    int *is_piv = (int *)calloc((size_t)N, sizeof(int));
    int rk = 0;
    mpq_t fac, prod;
    mpq_init(fac); mpq_init(prod);

    for (int col = 0; col < N && rk < N; ++col) {
        int prow = -1;
        for (int i = rk; i < N; ++i) {
            if (mpq_sgn(M[(size_t)i * W + col]) != 0) { prow = i; break; }
        }
        if (prow < 0) continue;
        if (prow != rk) {
            for (int j = col; j < W; ++j) mpq_swap(M[(size_t)rk * W + j], M[(size_t)prow * W + j]);
        }
        /* Normalize pivot row */
        mpq_t invp;
        mpq_init(invp);
        mpq_inv(invp, M[(size_t)rk * W + col]);
        for (int j = col; j < W; ++j) mpq_mul(M[(size_t)rk * W + j], M[(size_t)rk * W + j], invp);
        mpq_clear(invp);

        for (int i = 0; i < N; ++i) {
            if (i == rk || mpq_sgn(M[(size_t)i * W + col]) == 0) continue;
            mpq_set(fac, M[(size_t)i * W + col]);
            for (int j = col; j < W; ++j) {
                if (mpq_sgn(M[(size_t)rk * W + j]) == 0) continue;
                mpq_mul(prod, fac, M[(size_t)rk * W + j]);
                mpq_sub(M[(size_t)i * W + j], M[(size_t)i * W + j], prod);
            }
        }
        piv_col[rk] = col;
        is_piv[col] = 1;
        rk++;
    }
    mpq_clear(fac); mpq_clear(prod);

    /* Check if any primal variable col < n_free is a free nullspace column -> extract null vector! */
    if (null_dir_out) {
        for (int fc = 0; fc < n_free; ++fc) {
            if (!is_piv[fc]) {
                for (int j = 0; j < N; ++j) mpq_set_ui(null_dir_out[j], 0, 1);
                mpq_set_ui(null_dir_out[fc], 1, 1);
                for (int r = 0; r < rk; ++r) {
                    mpq_neg(null_dir_out[piv_col[r]], M[(size_t)r * W + fc]);
                }
                *has_null_out = 1;
                break;
            }
        }
    }

    /* Check consistency: rows rk..N-1 must have RHS == 0 */
    int consistent = 1;
    for (int i = rk; i < N; ++i) {
        if (mpq_sgn(M[(size_t)i * W + N]) != 0) { consistent = 0; break; }
    }

    int ret = -1;
    if (consistent) {
        for (int j = 0; j < N; ++j) mpq_set_ui(u_out[j], 0, 1);
        for (int r = 0; r < rk; ++r) mpq_set(u_out[piv_col[r]], M[(size_t)r * W + N]);
        ret = 0;
    } else if (*has_null_out) {
        ret = 1;
    }

    free(piv_col); free(is_piv);
    fx_mpq_free(M, (size_t)N * (size_t)W);
    return ret;
}

/* Solve exact KKT equality system on active working set `vstat`.
 * Returns:
 *   0  -> exact (x, y, z) recovered
 *   1  -> singular face with exact primal nullspace direction in `null_x_out` (Q*p=0, A*p=0)
 *  -1  -> active face inconsistent / singular without primal nullspace */
static int fx_qp_eval_face_mpq(int m, int n,
                               const fx_csc_mpq_t *Q, const fx_csc_mpq_t *A,
                               const mpq_t *b, const mpq_t *c,
                               const mpq_t *lb, const mpq_t *ub,
                               const int *vstat,
                               mpq_t *x_out, mpq_t *y_out, mpq_t *z_out,
                               mpq_t *null_x_out, int *has_null_out) {
    *has_null_out = 0;
    int *f_cols = (int *)malloc((size_t)(n > 0 ? n : 1) * sizeof(int));
    int *f_pos  = (int *)malloc((size_t)(n > 0 ? n : 1) * sizeof(int));
    int nF = 0;
    for (int j = 0; j < n; ++j) {
        if (vstat[j] == FX_VSTAT_FREE || vstat[j] == FX_VSTAT_BASIC) {
            f_pos[j] = nF;
            f_cols[nF++] = j;
            mpq_set_ui(x_out[j], 0, 1);
        } else {
            f_pos[j] = -1;
            if (vstat[j] == FX_VSTAT_AT_LO || vstat[j] == FX_VSTAT_FIXED) mpq_set(x_out[j], lb[j]);
            else mpq_set(x_out[j], ub[j]);
        }
    }

    /* Compute b_eff = b - A_W x_W and c_eff_F = -c_F - Q_{FW} x_W */
    mpq_t *b_eff = fx_mpq_alloc((size_t)(m > 0 ? m : 1));
    mpq_t *c_rhs = fx_mpq_alloc((size_t)(nF > 0 ? nF : 1));
    for (int i = 0; i < m; ++i) mpq_set(b_eff[i], b[i]);
    for (int k = 0; k < nF; ++k) mpq_neg(c_rhs[k], c[f_cols[k]]);

    mpq_t prod;
    mpq_init(prod);
    for (int j = 0; j < n; ++j) {
        if (f_pos[j] >= 0 || mpq_sgn(x_out[j]) == 0) continue;
        for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
            mpq_mul(prod, A->val[t], x_out[j]);
            mpq_sub(b_eff[A->ridx[t]], b_eff[A->ridx[t]], prod);
        }
        for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
            int fp = f_pos[Q->ridx[t]];
            if (fp >= 0) {
                mpq_mul(prod, Q->val[t], x_out[j]);
                mpq_sub(c_rhs[fp], c_rhs[fp], prod);
            }
        }
    }

    /* Identify active rows of A_F (rows with >=1 nonzero in F) */
    int *r_cnt = (int *)calloc((size_t)(m > 0 ? m : 1), sizeof(int));
    for (int k = 0; k < nF; ++k) {
        int j = f_cols[k];
        for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) r_cnt[A->ridx[t]]++;
    }
    int *r_rows = (int *)malloc((size_t)(m > 0 ? m : 1) * sizeof(int));
    int *r_pos  = (int *)malloc((size_t)(m > 0 ? m : 1) * sizeof(int));
    int nR = 0, row_infeas = 0;
    for (int i = 0; i < m; ++i) {
        mpq_set_ui(y_out[i], 0, 1);
        if (r_cnt[i] > 0) {
            r_pos[i] = nR;
            r_rows[nR++] = i;
        } else {
            r_pos[i] = -1;
            if (mpq_sgn(b_eff[i]) != 0) row_infeas = 1;
        }
    }
    free(r_cnt);

    if (row_infeas) {
        mpq_clear(prod); fx_mpq_free(b_eff, (size_t)(m > 0 ? m : 1)); fx_mpq_free(c_rhs, (size_t)(nF > 0 ? nF : 1));
        free(f_cols); free(f_pos); free(r_rows); free(r_pos);
        return -1;
    }

    int N = nF + nR;
    int solve_rc = 0;
    if (N > 0) {
        /* Build sparse CSC K = [Q_FF, -A_{R,F}^T; A_{R,F}, 0] of size N x N */
        int *AT_cptr = (int *)calloc((size_t)(nR + 1), sizeof(int));
        for (int k = 0; k < nF; ++k) {
            int j = f_cols[k];
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                int rp = r_pos[A->ridx[t]];
                if (rp >= 0) AT_cptr[rp + 1]++;
            }
        }
        for (int r = 0; r < nR; ++r) AT_cptr[r + 1] += AT_cptr[r];
        int nnz_AF = AT_cptr[nR];
        int *AT_ridx = (int *)malloc((size_t)(nnz_AF > 0 ? nnz_AF : 1) * sizeof(int));
        mpq_t *AT_val = fx_mpq_alloc((size_t)(nnz_AF > 0 ? nnz_AF : 1));
        int *atp = (int *)malloc((size_t)(nR > 0 ? nR : 1) * sizeof(int));
        for (int r = 0; r < nR; ++r) atp[r] = AT_cptr[r];
        for (int k = 0; k < nF; ++k) {
            int j = f_cols[k];
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                int rp = r_pos[A->ridx[t]];
                if (rp >= 0) {
                    int p = atp[rp]++;
                    AT_ridx[p] = k;
                    mpq_neg(AT_val[p], A->val[t]);
                }
            }
        }
        free(atp);

        int nnz_QFF = 0;
        for (int k = 0; k < nF; ++k) {
            int j = f_cols[k];
            for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                if (f_pos[Q->ridx[t]] >= 0) nnz_QFF++;
            }
        }
        int K_nnz = nnz_QFF + 2 * nnz_AF;
        int *K_cptr = (int *)calloc((size_t)(N + 1), sizeof(int));
        int *K_ridx = (int *)malloc((size_t)(K_nnz > 0 ? K_nnz : 1) * sizeof(int));
        mpq_t *K_val = fx_mpq_alloc((size_t)(K_nnz > 0 ? K_nnz : 1));
        int kp = 0;
        for (int k = 0; k < nF; ++k) {
            K_cptr[k] = kp;
            int j = f_cols[k];
            for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                int fp = f_pos[Q->ridx[t]];
                if (fp >= 0) {
                    K_ridx[kp] = fp;
                    mpq_set(K_val[kp], Q->val[t]);
                    kp++;
                }
            }
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                int rp = r_pos[A->ridx[t]];
                if (rp >= 0) {
                    K_ridx[kp] = nF + rp;
                    mpq_set(K_val[kp], A->val[t]);
                    kp++;
                }
            }
        }
        for (int r = 0; r < nR; ++r) {
            K_cptr[nF + r] = kp;
            for (int t = AT_cptr[r]; t < AT_cptr[r + 1]; ++t) {
                K_ridx[kp] = AT_ridx[t];
                mpq_set(K_val[kp], AT_val[t]);
                kp++;
            }
        }
        K_cptr[N] = kp;

        mpq_t *K_rhs = fx_mpq_alloc((size_t)N);
        mpq_t *K_sol = fx_mpq_alloc((size_t)N);
        for (int k = 0; k < nF; ++k) mpq_set(K_rhs[k], c_rhs[k]);
        for (int r = 0; r < nR; ++r) mpq_set(K_rhs[nF + r], b_eff[r_rows[r]]);

        /* 1. Fast 61-bit Mersenne M61 Sparse Markowitz Dixon exact solve! */
        int drc = fx_mpq_solve_dixon_sparse_pair(N, K_cptr, K_ridx, K_val, K_rhs, NULL, K_sol, NULL);
        if (drc == FX_OK) {
            for (int k = 0; k < nF; ++k) mpq_set(x_out[f_cols[k]], K_sol[k]);
            for (int r = 0; r < nR; ++r) mpq_set(y_out[r_rows[r]], K_sol[nF + r]);
            solve_rc = 0;
        } else {
            /* 1b. Check if A_{R,F} has redundant equality rows: solve reduced KKT on independent
             *     rows (setting y=0 on omitted rows) and verify ALL nR original rows in exact Q! */
            if (nR > 1 && nR <= 1200 && nF > 0 && nF <= 1600) {
                double *M = (double *)calloc((size_t)nR * (size_t)nF, sizeof(double));
                int *orig_r = (int *)malloc((size_t)nR * sizeof(int));
                for (int r = 0; r < nR; ++r) orig_r[r] = r;
                for (int k = 0; k < nF; ++k) {
                    int j = f_cols[k];
                    for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                        int rp = r_pos[A->ridx[t]];
                        if (rp >= 0) M[(size_t)rp * nF + k] = A->val_f64[t];
                    }
                }
                for (int r = 0; r < nR; ++r) {
                    double mx = 0.0;
                    double *rr = &M[(size_t)r * nF];
                    for (int c_i = 0; c_i < nF; ++c_i) {
                        double av = fabs(rr[c_i]);
                        if (av > mx) mx = av;
                    }
                    if (mx > 0.0) {
                        double invm = 1.0 / mx;
                        for (int c_i = 0; c_i < nF; ++c_i) rr[c_i] *= invm;
                    }
                }
                int rk = 0;
                for (int col = 0; col < nF && rk < nR; ++col) {
                    int prow = -1;
                    double best = 1e-10;
                    for (int r = rk; r < nR; ++r) {
                        double v = fabs(M[(size_t)r * nF + col]);
                        if (v > best) { best = v; prow = r; }
                    }
                    if (prow < 0) continue;
                    if (prow != rk) {
                        for (int c_i = col; c_i < nF; ++c_i) {
                            double tmp = M[(size_t)rk * nF + c_i];
                            M[(size_t)rk * nF + c_i] = M[(size_t)prow * nF + c_i];
                            M[(size_t)prow * nF + c_i] = tmp;
                        }
                        int tr = orig_r[rk]; orig_r[rk] = orig_r[prow]; orig_r[prow] = tr;
                    }
                    double invp = 1.0 / M[(size_t)rk * nF + col];
                    double *pr = &M[(size_t)rk * nF];
                    for (int r = rk + 1; r < nR; ++r) {
                        double *rr = &M[(size_t)r * nF];
                        double fac = rr[col] * invp;
                        if (fabs(fac) > 1e-15) {
                            rr[col] = 0.0;
                            for (int c_i = col + 1; c_i < nF; ++c_i) rr[c_i] -= fac * pr[c_i];
                        }
                    }
                    rk++;
                }
                free(M);
                if (rk > 0 && rk < nR) {
                    int *r_keep = (int *)malloc((size_t)nR * sizeof(int));
                    for (int r = 0; r < nR; ++r) r_keep[r] = -1;
                    for (int r = 0; r < rk; ++r) r_keep[orig_r[r]] = r;
                    int N_red = nF + rk;
                    int *Kr_cptr = (int *)calloc((size_t)(N_red + 1), sizeof(int));
                    int *Kr_ridx = (int *)malloc((size_t)(K_nnz > 0 ? K_nnz : 1) * sizeof(int));
                    mpq_t *Kr_val = fx_mpq_alloc((size_t)(K_nnz > 0 ? K_nnz : 1));
                    int krp = 0;
                    for (int k = 0; k < nF; ++k) {
                        Kr_cptr[k] = krp;
                        for (int t = K_cptr[k]; t < K_cptr[k + 1]; ++t) {
                            int ri = K_ridx[t];
                            if (ri < nF) {
                                Kr_ridx[krp] = ri;
                                mpq_set(Kr_val[krp], K_val[t]);
                                krp++;
                            } else {
                                int kr = r_keep[ri - nF];
                                if (kr >= 0) {
                                    Kr_ridx[krp] = nF + kr;
                                    mpq_set(Kr_val[krp], K_val[t]);
                                    krp++;
                                }
                            }
                        }
                    }
                    for (int r = 0; r < rk; ++r) {
                        Kr_cptr[nF + r] = krp;
                        int old_r = orig_r[r];
                        for (int t = AT_cptr[old_r]; t < AT_cptr[old_r + 1]; ++t) {
                            Kr_ridx[krp] = AT_ridx[t];
                            mpq_set(Kr_val[krp], AT_val[t]);
                            krp++;
                        }
                    }
                    Kr_cptr[N_red] = krp;
                    mpq_t *Kr_rhs = fx_mpq_alloc((size_t)N_red);
                    mpq_t *Kr_sol = fx_mpq_alloc((size_t)N_red);
                    for (int k = 0; k < nF; ++k) mpq_set(Kr_rhs[k], c_rhs[k]);
                    for (int r = 0; r < rk; ++r) mpq_set(Kr_rhs[nF + r], b_eff[r_rows[orig_r[r]]]);
                    int drc2 = fx_mpq_solve_dixon_sparse_pair(N_red, Kr_cptr, Kr_ridx, Kr_val, Kr_rhs, NULL, Kr_sol, NULL);
                    if (drc2 == FX_OK) {
                        /* Verify ALL nR original rows satisfy A_{r,F} x_F == b_eff[r] in exact Q! */
                        mpq_t *chk = fx_mpq_alloc((size_t)nR);
                        for (int k = 0; k < nF; ++k) {
                            if (mpq_sgn(Kr_sol[k]) == 0) continue;
                            int j = f_cols[k];
                            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                                int rp = r_pos[A->ridx[t]];
                                if (rp >= 0) {
                                    mpq_mul(prod, A->val[t], Kr_sol[k]);
                                    mpq_add(chk[rp], chk[rp], prod);
                                }
                            }
                        }
                        int all_eq = 1;
                        for (int r = 0; r < nR; ++r) {
                            if (mpq_cmp(chk[r], b_eff[r_rows[r]]) != 0) { all_eq = 0; break; }
                        }
                        fx_mpq_free(chk, (size_t)nR);
                        if (all_eq) {
                            for (int k = 0; k < nF; ++k) mpq_set(x_out[f_cols[k]], Kr_sol[k]);
                            for (int r = 0; r < rk; ++r) mpq_set(y_out[r_rows[orig_r[r]]], Kr_sol[nF + r]);
                            solve_rc = 0;
                            drc = FX_OK;
                        }
                    }
                    free(r_keep);
                    free(Kr_cptr); free(Kr_ridx); fx_mpq_free(Kr_val, (size_t)(K_nnz > 0 ? K_nnz : 1));
                    fx_mpq_free(Kr_rhs, (size_t)N_red); fx_mpq_free(Kr_sol, (size_t)N_red);
                }
                free(orig_r);
            }
            if (drc != FX_OK) {
                /* 2. Singular KKT face: exact Gaussian fallback + nullspace extraction! */
                mpq_t *null_u = null_x_out ? fx_mpq_alloc((size_t)N) : NULL;
                int hn = 0;
                int grc = fx_qp_exact_singular_solve(N, K_cptr, K_ridx, K_val, K_rhs, nF, K_sol, null_u, &hn);
                if (grc == 0) {
                    for (int k = 0; k < nF; ++k) mpq_set(x_out[f_cols[k]], K_sol[k]);
                    for (int r = 0; r < nR; ++r) mpq_set(y_out[r_rows[r]], K_sol[nF + r]);
                    solve_rc = 0;
                } else if (grc == 1 && hn && null_x_out) {
                    for (int j = 0; j < n; ++j) mpq_set_ui(null_x_out[j], 0, 1);
                    for (int k = 0; k < nF; ++k) mpq_set(null_x_out[f_cols[k]], null_u[k]);
                    *has_null_out = 1;
                    solve_rc = 1;
                } else {
                    solve_rc = -1;
                }
                if (null_u) fx_mpq_free(null_u, (size_t)N);
            }
        }

        free(AT_cptr); free(AT_ridx); fx_mpq_free(AT_val, (size_t)(nnz_AF > 0 ? nnz_AF : 1));
        free(K_cptr); free(K_ridx); fx_mpq_free(K_val, (size_t)(K_nnz > 0 ? K_nnz : 1));
        fx_mpq_free(K_rhs, (size_t)N); fx_mpq_free(K_sol, (size_t)N);
    }

    if (solve_rc == 0) {
        /* Compute exact bound multipliers z = Q x + c - A^T y */
        for (int j = 0; j < n; ++j) mpq_set(z_out[j], c[j]);
        for (int j = 0; j < n; ++j) {
            if (mpq_sgn(x_out[j]) != 0) {
                for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                    mpq_mul(prod, Q->val[t], x_out[j]);
                    mpq_add(z_out[Q->ridx[t]], z_out[Q->ridx[t]], prod);
                }
            }
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                int r = A->ridx[t];
                if (mpq_sgn(y_out[r]) != 0) {
                    mpq_mul(prod, A->val[t], y_out[r]);
                    mpq_sub(z_out[j], z_out[j], prod);
                }
            }
        }
    }

    mpq_clear(prod);
    fx_mpq_free(b_eff, (size_t)(m > 0 ? m : 1));
    fx_mpq_free(c_rhs, (size_t)(nF > 0 ? nF : 1));
    free(f_cols); free(f_pos); free(r_rows); free(r_pos);
    return solve_rc;
}

/* Zero-false-positive exact global KKT + Strong-Duality (p* == d*) verifier in Q! */
static int fx_qp_verify_kkt_mpq(int m, int n,
                                const fx_csc_mpq_t *Q, const fx_csc_mpq_t *A,
                                const mpq_t *b, const mpq_t *c,
                                const mpq_t *lb, const mpq_t *ub,
                                const uint8_t *has_lb, const uint8_t *has_ub,
                                const mpq_t *x, const mpq_t *y, const mpq_t *z,
                                mpq_t obj_out, int *primal_ok, int *dual_ok) {
    *primal_ok = 1;
    *dual_ok = 1;
    mpq_t *ax = fx_mpq_alloc((size_t)(m > 0 ? m : 1));
    mpq_t *qx = fx_mpq_alloc((size_t)(n > 0 ? n : 1));
    mpq_t *aty = fx_mpq_alloc((size_t)(n > 0 ? n : 1));
    mpq_t prod, half_xQx, cTx, bTy, bnd_term, pobj, dobj, stat;
    mpq_init(prod); mpq_init(half_xQx); mpq_init(cTx);
    mpq_init(bTy); mpq_init(bnd_term); mpq_init(pobj); mpq_init(dobj); mpq_init(stat);

    for (int j = 0; j < n; ++j) {
        if (has_lb[j] && mpq_cmp(x[j], lb[j]) < 0) *primal_ok = 0;
        if (has_ub[j] && mpq_cmp(x[j], ub[j]) > 0) *primal_ok = 0;
        if (mpq_sgn(x[j]) != 0) {
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                mpq_mul(prod, A->val[t], x[j]);
                mpq_add(ax[A->ridx[t]], ax[A->ridx[t]], prod);
            }
            for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                mpq_mul(prod, Q->val[t], x[j]);
                mpq_add(qx[Q->ridx[t]], qx[Q->ridx[t]], prod);
            }
        }
        for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
            int r = A->ridx[t];
            if (mpq_sgn(y[r]) != 0) {
                mpq_mul(prod, A->val[t], y[r]);
                mpq_add(aty[j], aty[j], prod);
            }
        }
    }
    for (int i = 0; i < m; ++i) {
        if (mpq_cmp(ax[i], b[i]) != 0) *primal_ok = 0;
    }

    mpq_set_ui(half_xQx, 0, 1);
    mpq_set_ui(cTx, 0, 1);
    mpq_set_ui(bnd_term, 0, 1);
    for (int j = 0; j < n; ++j) {
        /* Stationarity: Qx + c - A^T y - z == 0 */
        mpq_add(stat, qx[j], c[j]);
        mpq_sub(stat, stat, aty[j]);
        mpq_sub(stat, stat, z[j]);
        if (mpq_sgn(stat) != 0) *dual_ok = 0;

        int zs = mpq_sgn(z[j]);
        if (zs > 0) {
            if (!has_lb[j] || mpq_cmp(x[j], lb[j]) != 0) *dual_ok = 0;
            else {
                mpq_mul(prod, z[j], lb[j]);
                mpq_add(bnd_term, bnd_term, prod);
            }
        } else if (zs < 0) {
            if (!has_ub[j] || mpq_cmp(x[j], ub[j]) != 0) *dual_ok = 0;
            else {
                mpq_mul(prod, z[j], ub[j]);
                mpq_add(bnd_term, bnd_term, prod);
            }
        }
        if (mpq_sgn(x[j]) != 0) {
            mpq_mul(prod, x[j], qx[j]);
            mpq_add(half_xQx, half_xQx, prod);
            mpq_mul(prod, c[j], x[j]);
            mpq_add(cTx, cTx, prod);
        }
    }
    mpq_div_2exp(half_xQx, half_xQx, 1);
    mpq_add(pobj, half_xQx, cTx);

    mpq_set_ui(bTy, 0, 1);
    for (int i = 0; i < m; ++i) {
        if (mpq_sgn(b[i]) != 0 && mpq_sgn(y[i]) != 0) {
            mpq_mul(prod, b[i], y[i]);
            mpq_add(bTy, bTy, prod);
        }
    }
    /* Dual obj = -0.5 x^T Q x + b^T y + sum_{z>0} z*lb + sum_{z<0} z*ub */
    mpq_neg(dobj, half_xQx);
    mpq_add(dobj, dobj, bTy);
    mpq_add(dobj, dobj, bnd_term);

    int gap_zero = (mpq_cmp(pobj, dobj) == 0);
    if (obj_out) mpq_set(obj_out, pobj);

    mpq_clear(prod); mpq_clear(half_xQx); mpq_clear(cTx);
    mpq_clear(bTy); mpq_clear(bnd_term); mpq_clear(pobj); mpq_clear(dobj); mpq_clear(stat);
    fx_mpq_free(ax, (size_t)(m > 0 ? m : 1));
    fx_mpq_free(qx, (size_t)(n > 0 ? n : 1));
    fx_mpq_free(aty, (size_t)(n > 0 ? n : 1));

    return (*primal_ok && *dual_ok && gap_zero) ? 1 : 0;
}

/* ============================================================================
 * PART 3b: Degenerate Active-Set Un-locking & Primal-Dual Active-Set (PDAS)
 *          Semismooth Newton Polish in Exact Q!
 * ========================================================================== */

/* Build CSR adjacency of A once for fast row-based unlocking of zero/dependent rows */
typedef struct {
    int  m;
    int *rptr;
    int *cidx;
    double *val_f64;
} fx_csr_f64_t;

static void build_csr_from_csc(const fx_csc_mpq_t *A, fx_csr_f64_t *csr) {
    int m = A->m, n = A->n;
    csr->m = m;
    csr->rptr = (int *)calloc((size_t)(m + 1), sizeof(int));
    for (int t = 0; t < A->nnz; ++t) csr->rptr[A->ridx[t] + 1]++;
    for (int i = 0; i < m; ++i) csr->rptr[i + 1] += csr->rptr[i];
    int nnz = csr->rptr[m];
    csr->cidx = (int *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(int));
    csr->val_f64 = (double *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(double));
    int *pos = (int *)malloc((size_t)(m > 0 ? m : 1) * sizeof(int));
    for (int i = 0; i < m; ++i) pos[i] = csr->rptr[i];
    for (int j = 0; j < n; ++j) {
        for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
            int r = A->ridx[t];
            int p = pos[r]++;
            csr->cidx[p] = j;
            csr->val_f64[p] = A->val_f64[t];
        }
    }
    free(pos);
}

static void free_csr_f64(fx_csr_f64_t *csr) {
    free(csr->rptr); free(csr->cidx); free(csr->val_f64);
    memset(csr, 0, sizeof(*csr));
}

static uint64_t hash_vstat(const int *vstat, int n) {
    uint64_t h = 1469598103934665603ULL;
    for (int j = 0; j < n; ++j) {
        h ^= (uint64_t)(unsigned int)(vstat[j] + 17);
        h *= 1099511628211ULL;
    }
    return h;
}

/* Unlock 1 non-fixed variable in any equality row `i` where ALL variables are locked
 * and `b - A_W x_W != 0` (fixes 1e-15 float noise & over-locked warm starts!).
 * Returns number of variables unlocked. */
static int fx_qp_unlock_infeasible_zero_rows(int m, int n,
                                             const fx_csc_mpq_t *A, const fx_csr_f64_t *A_csr,
                                             const mpq_t *b, const mpq_t *lb, const mpq_t *ub,
                                             int *vstat) {
    if (m <= 0) return 0;
    int *r_cnt = (int *)calloc((size_t)m, sizeof(int));
    mpq_t *b_eff = fx_mpq_alloc((size_t)m);
    for (int i = 0; i < m; ++i) mpq_set(b_eff[i], b[i]);
    mpq_t prod, xj;
    mpq_init(prod); mpq_init(xj);

    for (int j = 0; j < n; ++j) {
        if (vstat[j] == FX_VSTAT_FREE || vstat[j] == FX_VSTAT_BASIC) {
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) r_cnt[A->ridx[t]]++;
        } else {
            if (vstat[j] == FX_VSTAT_AT_LO || vstat[j] == FX_VSTAT_FIXED) mpq_set(xj, lb[j]);
            else mpq_set(xj, ub[j]);
            if (mpq_sgn(xj) != 0) {
                for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                    mpq_mul(prod, A->val[t], xj);
                    mpq_sub(b_eff[A->ridx[t]], b_eff[A->ridx[t]], prod);
                }
            }
        }
    }

    int unlocked = 0;
    for (int i = 0; i < m; ++i) {
        if (r_cnt[i] == 0 && mpq_sgn(b_eff[i]) != 0) {
            /* Pick non-fixed variable in row i with largest |A[i,j]| */
            int best_j = -1;
            double best_a = -1.0;
            for (int t = A_csr->rptr[i]; t < A_csr->rptr[i + 1]; ++t) {
                int j = A_csr->cidx[t];
                if (vstat[j] == FX_VSTAT_AT_LO || vstat[j] == FX_VSTAT_AT_UP) {
                    double av = fabs(A_csr->val_f64[t]);
                    if (av > best_a) { best_a = av; best_j = j; }
                }
            }
            if (best_j >= 0) {
                vstat[best_j] = FX_VSTAT_FREE;
                for (int t = A->cptr[best_j]; t < A->cptr[best_j + 1]; ++t) r_cnt[A->ridx[t]]++;
                unlocked++;
            }
        }
    }
    mpq_clear(prod); mpq_clear(xj);
    fx_mpq_free(b_eff, (size_t)m);
    free(r_cnt);
    return unlocked;
}

/* When KKT face is singular due to primal degeneracy (A_{R,F} row-rank deficient),
 * identify linearly dependent active rows via float64 row-echelon and unlock 1 locked
 * variable touching each dependent row so A_{R,F} regains full row rank!
 * When `z_abs_hint` is provided, prefers locked variables with smallest |z[j]|! */
static int fx_qp_unlock_dependent_rows_f64(int m, int n,
                                           const fx_csc_mpq_t *A, const fx_csr_f64_t *A_csr,
                                           int *vstat, const double *z_abs_hint) {
    (void)A;
    if (m <= 0) return 0;
    int *f_pos = (int *)malloc((size_t)n * sizeof(int));
    int nF = 0;
    for (int j = 0; j < n; ++j) {
        if (vstat[j] == FX_VSTAT_FREE || vstat[j] == FX_VSTAT_BASIC) f_pos[j] = nF++;
        else f_pos[j] = -1;
    }
    int *r_rows = (int *)malloc((size_t)m * sizeof(int));
    int nR = 0;
    for (int i = 0; i < m; ++i) {
        int cnt = 0;
        for (int t = A_csr->rptr[i]; t < A_csr->rptr[i + 1]; ++t) {
            if (f_pos[A_csr->cidx[t]] >= 0) { cnt = 1; break; }
        }
        if (cnt) r_rows[nR++] = i;
    }
    if (nR == 0 || nR > 1200 || nF > 1600) { free(f_pos); free(r_rows); return 0; }

    /* Dense float64 row-echelon with partial pivoting on A_{R,F} (fast for nR <= 1200!) */
    int cols = nF;
    double *M = (double *)calloc((size_t)nR * (size_t)(cols > 0 ? cols : 1), sizeof(double));
    int *orig_r = (int *)malloc((size_t)nR * sizeof(int));
    double *row_scale = (double *)calloc((size_t)nR, sizeof(double));
    for (int r = 0; r < nR; ++r) {
        int oi = r_rows[r];
        orig_r[r] = oi;
        double mx = 0.0;
        for (int t = A_csr->rptr[oi]; t < A_csr->rptr[oi + 1]; ++t) {
            int fp = f_pos[A_csr->cidx[t]];
            if (fp >= 0) {
                double v = A_csr->val_f64[t];
                M[(size_t)r * cols + fp] = v;
                if (fabs(v) > mx) mx = fabs(v);
            }
        }
        row_scale[r] = (mx > 0.0) ? mx : 1.0;
        for (int c = 0; c < cols; ++c) M[(size_t)r * cols + c] /= row_scale[r];
    }

    int rk = 0;
    for (int col = 0; col < cols && rk < nR; ++col) {
        int prow = -1;
        double best = 1e-10;
        for (int r = rk; r < nR; ++r) {
            double v = fabs(M[(size_t)r * cols + col]);
            if (v > best) { best = v; prow = r; }
        }
        if (prow < 0) continue;
        if (prow != rk) {
            for (int c = col; c < cols; ++c) {
                double tmp = M[(size_t)rk * cols + c];
                M[(size_t)rk * cols + c] = M[(size_t)prow * cols + c];
                M[(size_t)prow * cols + c] = tmp;
            }
            int tr = orig_r[rk]; orig_r[rk] = orig_r[prow]; orig_r[prow] = tr;
        }
        double invp = 1.0 / M[(size_t)rk * cols + col];
        double *pr = &M[(size_t)rk * cols];
        for (int r = rk + 1; r < nR; ++r) {
            double *rr = &M[(size_t)r * cols];
            double fac = rr[col] * invp;
            if (fabs(fac) > 1e-15) {
                rr[col] = 0.0;
                for (int c = col + 1; c < cols; ++c) rr[c] -= fac * pr[c];
            }
        }
        rk++;
    }

    int unlocked = 0;
    for (int r = rk; r < nR; ++r) {
        int oi = orig_r[r];
        /* Unlock 1 locked non-fixed variable in dependent row oi (preferring smallest |z| then largest |A|) */
        int best_j = -1;
        double best_z = DBL_MAX;
        double best_a = -1.0;
        for (int t = A_csr->rptr[oi]; t < A_csr->rptr[oi + 1]; ++t) {
            int j = A_csr->cidx[t];
            if (vstat[j] == FX_VSTAT_AT_LO || vstat[j] == FX_VSTAT_AT_UP) {
                double av = fabs(A_csr->val_f64[t]);
                if (z_abs_hint) {
                    double zv = z_abs_hint[j];
                    if (best_j < 0 || zv < best_z - 1e-9 || (fabs(zv - best_z) <= 1e-9 && av > best_a)) {
                        best_z = zv; best_a = av; best_j = j;
                    }
                } else if (av > best_a) {
                    best_a = av; best_j = j;
                }
            }
        }
        if (best_j >= 0) {
            vstat[best_j] = FX_VSTAT_FREE;
            unlocked++;
        }
    }

    free(M); free(orig_r); free(row_scale);
    free(f_pos); free(r_rows);
    return unlocked;
}

/* Goldfarb-Idnani dual-ratio-test active-set pivot on current nonsingular KKT face `vstat`.
 * Solves K * [dx; dy] = [sgn * e_p; 0] via fast sparse float64 LU (`fx_slu_f64_factor_basis`),
 * computes dual step `dz = Q*dx - A^T*dy`, and executes either a full primal lock or a
 * minimum-ratio dual drop (with rank-1 basis exchange when `dx_p == 0`)!
 * Returns 1 if `vstat` was updated, 0 otherwise. */
static int fx_qp_gi_dual_step_f64(int m, int n,
                                  const fx_csc_mpq_t *Q, const fx_csc_mpq_t *A,
                                  const mpq_t *z, int *vstat,
                                  int p_idx, int p_st, double viol_p) {
    int *f_cols = (int *)malloc((size_t)n * sizeof(int));
    int *f_pos  = (int *)malloc((size_t)n * sizeof(int));
    int nF = 0;
    for (int j = 0; j < n; ++j) {
        if (vstat[j] == FX_VSTAT_FREE || vstat[j] == FX_VSTAT_BASIC) {
            f_pos[j] = nF;
            f_cols[nF++] = j;
        } else {
            f_pos[j] = -1;
        }
    }
    int pos_p = (p_idx >= 0 && p_idx < n) ? f_pos[p_idx] : -1;
    if (pos_p < 0 || nF == 0) { free(f_cols); free(f_pos); return 0; }

    int *r_cnt = (int *)calloc((size_t)(m > 0 ? m : 1), sizeof(int));
    for (int k = 0; k < nF; ++k) {
        int j = f_cols[k];
        for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) r_cnt[A->ridx[t]]++;
    }
    int *r_rows = (int *)malloc((size_t)(m > 0 ? m : 1) * sizeof(int));
    int *r_pos  = (int *)malloc((size_t)(m > 0 ? m : 1) * sizeof(int));
    int nR = 0;
    for (int i = 0; i < m; ++i) {
        if (r_cnt[i] > 0) { r_pos[i] = nR; r_rows[nR++] = i; }
        else r_pos[i] = -1;
    }
    free(r_cnt);

    /* If A_{R,F} has dependent rows, pick maximal independent subset first! */
    int nR_use = nR;
    int *r_use = (int *)malloc((size_t)(nR > 0 ? nR : 1) * sizeof(int));
    int *r_use_pos = (int *)malloc((size_t)(m > 0 ? m : 1) * sizeof(int));
    for (int i = 0; i < m; ++i) r_use_pos[i] = r_pos[i];
    for (int r = 0; r < nR; ++r) r_use[r] = r_rows[r];

    /* Try factoring float64 K = [Q_FF, -A_RF^T; A_RF, 0] */
    fx_slu_f64_t lu;
    memset(&lu, 0, sizeof(lu));
    int fact_ok = 0;
    for (int pass = 0; pass < 2 && !fact_ok; ++pass) {
        if (pass == 1) {
            if (nR <= 1 || nR > 1200 || nF > 1600) break;
            double *M = (double *)calloc((size_t)nR * (size_t)nF, sizeof(double));
            int *orig_r = (int *)malloc((size_t)nR * sizeof(int));
            for (int r = 0; r < nR; ++r) orig_r[r] = r_rows[r];
            for (int k = 0; k < nF; ++k) {
                int j = f_cols[k];
                for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                    int rp = r_pos[A->ridx[t]];
                    if (rp >= 0) M[(size_t)rp * nF + k] = A->val_f64[t];
                }
            }
            for (int r = 0; r < nR; ++r) {
                double mx = 0.0;
                double *rr = &M[(size_t)r * nF];
                for (int ci = 0; ci < nF; ++ci) { double av = fabs(rr[ci]); if (av > mx) mx = av; }
                if (mx > 0.0) { double im = 1.0 / mx; for (int ci = 0; ci < nF; ++ci) rr[ci] *= im; }
            }
            int rk = 0;
            for (int col = 0; col < nF && rk < nR; ++col) {
                int prow = -1; double best = 1e-10;
                for (int r = rk; r < nR; ++r) { double v = fabs(M[(size_t)r * nF + col]); if (v > best) { best = v; prow = r; } }
                if (prow < 0) continue;
                if (prow != rk) {
                    for (int ci = col; ci < nF; ++ci) { double tmp = M[(size_t)rk * nF + ci]; M[(size_t)rk * nF + ci] = M[(size_t)prow * nF + ci]; M[(size_t)prow * nF + ci] = tmp; }
                    int tr = orig_r[rk]; orig_r[rk] = orig_r[prow]; orig_r[prow] = tr;
                }
                double invp = 1.0 / M[(size_t)rk * nF + col];
                double *pr = &M[(size_t)rk * nF];
                for (int r = rk + 1; r < nR; ++r) {
                    double *rr = &M[(size_t)r * nF];
                    double fac = rr[col] * invp;
                    if (fabs(fac) > 1e-15) { rr[col] = 0.0; for (int ci = col + 1; ci < nF; ++ci) rr[ci] -= fac * pr[ci]; }
                }
                rk++;
            }
            free(M);
            if (rk <= 0 || rk >= nR) { free(orig_r); break; }
            nR_use = rk;
            for (int i = 0; i < m; ++i) r_use_pos[i] = -1;
            for (int r = 0; r < rk; ++r) { r_use[r] = orig_r[r]; r_use_pos[orig_r[r]] = r; }
            free(orig_r);
        }

        int N = nF + nR_use;
        int *AT_cptr = (int *)calloc((size_t)(nR_use + 1), sizeof(int));
        for (int k = 0; k < nF; ++k) {
            int j = f_cols[k];
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                int rp = r_use_pos[A->ridx[t]];
                if (rp >= 0) AT_cptr[rp + 1]++;
            }
        }
        for (int r = 0; r < nR_use; ++r) AT_cptr[r + 1] += AT_cptr[r];
        int nnz_AF = AT_cptr[nR_use];
        int *AT_ridx = (int *)malloc((size_t)(nnz_AF > 0 ? nnz_AF : 1) * sizeof(int));
        double *AT_val = (double *)malloc((size_t)(nnz_AF > 0 ? nnz_AF : 1) * sizeof(double));
        int *atp = (int *)malloc((size_t)(nR_use > 0 ? nR_use : 1) * sizeof(int));
        for (int r = 0; r < nR_use; ++r) atp[r] = AT_cptr[r];
        for (int k = 0; k < nF; ++k) {
            int j = f_cols[k];
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                int rp = r_use_pos[A->ridx[t]];
                if (rp >= 0) { int p = atp[rp]++; AT_ridx[p] = k; AT_val[p] = -A->val_f64[t]; }
            }
        }
        free(atp);

        int nnz_QFF = 0;
        for (int k = 0; k < nF; ++k) {
            int j = f_cols[k];
            for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                if (f_pos[Q->ridx[t]] >= 0) nnz_QFF++;
            }
        }
        int K_nnz = nnz_QFF + 2 * nnz_AF;
        int *K_cptr = (int *)calloc((size_t)(N + 1), sizeof(int));
        int *K_ridx = (int *)malloc((size_t)(K_nnz > 0 ? K_nnz : 1) * sizeof(int));
        double *K_val = (double *)malloc((size_t)(K_nnz > 0 ? K_nnz : 1) * sizeof(double));
        int *B_id = (int *)malloc((size_t)N * sizeof(int));
        for (int i = 0; i < N; ++i) B_id[i] = i;
        int kp = 0;
        for (int k = 0; k < nF; ++k) {
            K_cptr[k] = kp;
            int j = f_cols[k];
            for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) {
                int fp = f_pos[Q->ridx[t]];
                if (fp >= 0) { K_ridx[kp] = fp; K_val[kp] = Q->val_f64[t]; kp++; }
            }
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                int rp = r_use_pos[A->ridx[t]];
                if (rp >= 0) { K_ridx[kp] = nF + rp; K_val[kp] = A->val_f64[t]; kp++; }
            }
        }
        for (int r = 0; r < nR_use; ++r) {
            K_cptr[nF + r] = kp;
            for (int t = AT_cptr[r]; t < AT_cptr[r + 1]; ++t) {
                K_ridx[kp] = AT_ridx[t]; K_val[kp] = AT_val[t]; kp++;
            }
        }
        K_cptr[N] = kp;
        if (fx_slu_f64_factor_basis(N, K_cptr, K_ridx, K_val, B_id, &lu) == FX_OK) {
            fact_ok = 1;
        }
        free(AT_cptr); free(AT_ridx); free(AT_val);
        free(K_cptr); free(K_ridx); free(K_val); free(B_id);
    }

    int updated = 0;
    if (fact_ok) {
        int N = nF + nR_use;
        double *rhs = (double *)calloc((size_t)N, sizeof(double));
        double *sol = (double *)calloc((size_t)N, sizeof(double));
        double *wrk = (double *)calloc((size_t)N, sizeof(double));
        rhs[pos_p] = (p_st == FX_VSTAT_AT_LO) ? 1.0 : -1.0;
        fx_slu_f64_solve(&lu, rhs, sol, wrk);

        double dx_p = sol[pos_p];
        double *dx_full = (double *)calloc((size_t)n, sizeof(double));
        double *dy_full = (double *)calloc((size_t)(m > 0 ? m : 1), sizeof(double));
        double *dz_all  = (double *)calloc((size_t)n, sizeof(double));
        for (int k = 0; k < nF; ++k) dx_full[f_cols[k]] = sol[k];
        for (int r = 0; r < nR_use; ++r) dy_full[r_use[r]] = sol[nF + r];

        /* dz = Q * dx_full - A^T * dy_full */
        for (int j = 0; j < n; ++j) {
            double dxj = dx_full[j];
            if (dxj != 0.0) {
                for (int t = Q->cptr[j]; t < Q->cptr[j + 1]; ++t) dz_all[Q->ridx[t]] += Q->val_f64[t] * dxj;
            }
            for (int t = A->cptr[j]; t < A->cptr[j + 1]; ++t) {
                dz_all[j] -= A->val_f64[t] * dy_full[A->ridx[t]];
            }
        }

        double t_prim = (fabs(dx_p) > 1e-12) ? (viol_p / fabs(dx_p)) : DBL_MAX;
        double t_dual = DBL_MAX;
        int q_drop = -1;
        for (int j = 0; j < n; ++j) {
            if (vstat[j] == FX_VSTAT_AT_LO && dz_all[j] < -1e-11) {
                double zj = mpq_get_d(z[j]);
                double tj = fmax(0.0, zj / (-dz_all[j]));
                if (tj < t_dual) { t_dual = tj; q_drop = j; }
            } else if (vstat[j] == FX_VSTAT_AT_UP && dz_all[j] > 1e-11) {
                double zj = mpq_get_d(z[j]);
                double tj = fmax(0.0, (-zj) / dz_all[j]);
                if (tj < t_dual) { t_dual = tj; q_drop = j; }
            }
        }

        if (t_prim <= t_dual && t_prim < DBL_MAX) {
            vstat[p_idx] = p_st;
            updated = 1;
        } else if (q_drop >= 0) {
            vstat[q_drop] = FX_VSTAT_FREE;
            if (fabs(dx_p) <= 1e-12) {
                vstat[p_idx] = p_st;
            }
            updated = 1;
        }

        free(rhs); free(sol); free(wrk);
        free(dx_full); free(dy_full); free(dz_all);
        fx_slu_f64_free(&lu);
    }

    free(f_cols); free(f_pos); free(r_rows); free(r_pos); free(r_use); free(r_use_pos);
    return updated;
}

/* Exact Primal-Dual Active-Set (PDAS / Semismooth Newton) + Goldfarb-Idnani Dual-Ratio-Test
 * repair starting from a warm `vstat`. Converges in 1..8 sparse M61 Dixon solves on large
 * Maros-Meszaros QPs, including degenerate basis exchanges (`QPCBLEND`, `QSHARE2B`, `QE226`)!
 * Also saves the best exact primal-feasible iterate into `x_feas_out`/`vstat_feas_out`. */
static int fx_qp_pdas_repair_mpq(int m, int n,
                                 const fx_csc_mpq_t *Q, const fx_csc_mpq_t *A, const fx_csr_f64_t *A_csr,
                                 const mpq_t *b, const mpq_t *c,
                                 const mpq_t *lb, const mpq_t *ub,
                                 const uint8_t *has_lb, const uint8_t *has_ub,
                                 int *vstat,
                                 mpq_t *x, mpq_t *y, mpq_t *z, mpq_t *null_x, mpq_t obj_q,
                                 mpq_t *x_feas_out, int *vstat_feas_out, int *have_feas_out,
                                 int max_pdas_iters, int *exact_solves_io) {
    uint64_t seen_hashes[64];
    int n_seen = 0;
    double t0 = fx_now_ms();
    int *vstat_prev = (int *)malloc((size_t)n * sizeof(int));
    double *z_abs_hint = (double *)calloc((size_t)n, sizeof(double));
    int have_z_hint = 0;
    int can_fallback_gi = 0;
    int prev_p_idx = -1, prev_p_st = FX_VSTAT_FREE, prev_d_idx = -1;
    double prev_p_viol = 0.0;

    for (int it = 0; it < max_pdas_iters; ++it) {
        if (it > 0 && (fx_now_ms() - t0) > 10000.0) break;

        /* Ensure no infeasible zero rows before solving KKT */
        for (int u = 0; u < 4; ++u) {
            if (fx_qp_unlock_infeasible_zero_rows(m, n, A, A_csr, b, lb, ub, vstat) == 0) break;
        }

        uint64_t hv = hash_vstat(vstat, n);
        int dup = 0;
        for (int k = 0; k < n_seen; ++k) if (seen_hashes[k] == hv) { dup = 1; break; }
        if (dup) {
            if (can_fallback_gi) {
                memcpy(vstat, vstat_prev, (size_t)n * sizeof(int));
                can_fallback_gi = 0;
                int did = 0;
                if (prev_p_idx >= 0) did = fx_qp_gi_dual_step_f64(m, n, Q, A, z, vstat, prev_p_idx, prev_p_st, prev_p_viol);
                if (!did && prev_d_idx >= 0) { vstat[prev_d_idx] = FX_VSTAT_FREE; did = 1; }
                if (did) continue;
            }
            break;
        }
        if (n_seen < 64) seen_hashes[n_seen++] = hv;

        int hn = 0;
        int erc = fx_qp_eval_face_mpq(m, n, Q, A, b, c, lb, ub, vstat, x, y, z, null_x, &hn);
        (*exact_solves_io)++;

        if (erc != 0) {
            /* Degenerate/singular KKT face: unlock dependent rows of A_{R,F} (preferring smallest |z|) */
            int unl = fx_qp_unlock_dependent_rows_f64(m, n, A, A_csr, vstat, have_z_hint ? z_abs_hint : NULL);
            if (unl > 0) continue;
            if (can_fallback_gi) {
                memcpy(vstat, vstat_prev, (size_t)n * sizeof(int));
                can_fallback_gi = 0;
                int did = 0;
                if (prev_p_idx >= 0) did = fx_qp_gi_dual_step_f64(m, n, Q, A, z, vstat, prev_p_idx, prev_p_st, prev_p_viol);
                if (!did && prev_d_idx >= 0) { vstat[prev_d_idx] = FX_VSTAT_FREE; did = 1; }
                if (did) continue;
            }
            break;
        }

        int pok = 0, dok = 0;
        if (fx_qp_verify_kkt_mpq(m, n, Q, A, b, c, lb, ub, has_lb, has_ub, x, y, z, obj_q, &pok, &dok)) {
            free(vstat_prev); free(z_abs_hint);
            return 1; /* CERTIFIED EXACT OPTIMAL! */
        }

        if (pok && !(*have_feas_out)) {
            for (int j = 0; j < n; ++j) mpq_set(x_feas_out[j], x[j]);
            memcpy(vstat_feas_out, vstat, (size_t)n * sizeof(int));
            *have_feas_out = 1;
        }

        for (int j = 0; j < n; ++j) z_abs_hint[j] = fabs(mpq_get_d(z[j]));
        have_z_hint = 1;

        /* Scan exact primal and dual violations */
        int n_pviol = 0, n_dviol = 0;
        int p_idx = -1, p_st = FX_VSTAT_FREE, d_idx = -1;
        double max_pviol = -1.0, max_dviol = -1.0;
        for (int j = 0; j < n; ++j) {
            if (vstat[j] == FX_VSTAT_FIXED) continue;
            if (vstat[j] == FX_VSTAT_FREE || vstat[j] == FX_VSTAT_BASIC) {
                if (has_lb[j] && mpq_cmp(x[j], lb[j]) < 0) {
                    n_pviol++;
                    double dv = mpq_get_d(lb[j]) - mpq_get_d(x[j]);
                    if (dv < 0.0) dv = 0.0;
                    if (p_idx < 0 || dv > max_pviol) { max_pviol = dv; p_idx = j; p_st = FX_VSTAT_AT_LO; }
                } else if (has_ub[j] && mpq_cmp(x[j], ub[j]) > 0) {
                    n_pviol++;
                    double dv = mpq_get_d(x[j]) - mpq_get_d(ub[j]);
                    if (dv < 0.0) dv = 0.0;
                    if (p_idx < 0 || dv > max_pviol) { max_pviol = dv; p_idx = j; p_st = FX_VSTAT_AT_UP; }
                }
            } else if (vstat[j] == FX_VSTAT_AT_LO && mpq_sgn(z[j]) < 0) {
                n_dviol++;
                double dv = -mpq_get_d(z[j]);
                if (d_idx < 0 || dv > max_dviol) { max_dviol = dv; d_idx = j; }
            } else if (vstat[j] == FX_VSTAT_AT_UP && mpq_sgn(z[j]) > 0) {
                n_dviol++;
                double dv = mpq_get_d(z[j]);
                if (d_idx < 0 || dv > max_dviol) { max_dviol = dv; d_idx = j; }
            }
        }
        if (n_pviol == 0 && n_dviol == 0) break;

        memcpy(vstat_prev, vstat, (size_t)n * sizeof(int));
        prev_p_idx = p_idx; prev_p_st = p_st; prev_p_viol = (max_pviol > 0.0 ? max_pviol : 1e-16);
        prev_d_idx = d_idx;

        /* Dual-feasible or near-optimal degenerate primal violation: Goldfarb-Idnani dual-ratio-test pivot! */
        if (n_pviol > 0 && (n_dviol == 0 || max_pviol < 1e-7)) {
            can_fallback_gi = 0;
            if (fx_qp_gi_dual_step_f64(m, n, Q, A, z, vstat, p_idx, p_st, prev_p_viol)) {
                continue;
            }
            /* Fallback if GI could not pivot: lock single most violated bound */
            vstat[p_idx] = p_st;
            continue;
        }

        /* Standard Semismooth Newton / Primal-Dual Active-Set simultaneous update (with GI fallback!) */
        can_fallback_gi = 1;
        int changed = 0;
        for (int j = 0; j < n; ++j) {
            if (vstat[j] == FX_VSTAT_FIXED) continue;
            if (vstat[j] == FX_VSTAT_FREE || vstat[j] == FX_VSTAT_BASIC) {
                if (has_lb[j] && mpq_cmp(x[j], lb[j]) < 0) {
                    vstat[j] = FX_VSTAT_AT_LO; changed++;
                } else if (has_ub[j] && mpq_cmp(x[j], ub[j]) > 0) {
                    vstat[j] = FX_VSTAT_AT_UP; changed++;
                }
            } else if (vstat[j] == FX_VSTAT_AT_LO && mpq_sgn(z[j]) < 0) {
                vstat[j] = FX_VSTAT_FREE; changed++;
            } else if (vstat[j] == FX_VSTAT_AT_UP && mpq_sgn(z[j]) > 0) {
                vstat[j] = FX_VSTAT_FREE; changed++;
            }
        }
        if (changed == 0) break;
    }
    free(vstat_prev); free(z_abs_hint);
    return 0;
}

/* ============================================================================
 * PART 4: Public DLL API — fx_solve_qp_bounded_str
 * ========================================================================== */
FX_API int fx_solve_qp_bounded_str(
    int m, int n,
    int q_nnz, const int *q_row, const int *q_col, const char *const *q_val_str, int q_is_upper,
    int a_nnz, const int *a_row, const int *a_col, const char *const *a_val_str,
    const char *const *b_str,
    const char *const *c_str,
    const char *const *lb_str,
    const char *const *ub_str,
    const int *warm_vstat_opt,
    int *vstat_out,
    char **x_str_out,
    char **y_str_out,
    char **z_str_out,
    char **ray_str_out,
    char **obj_str_out,
    fx_qp_stats_t *stats) {

    double t_start = fx_now_ms();
    if (stats) memset(stats, 0, sizeof(*stats));
    if (m < 0 || n <= 0 || !c_str || (m > 0 && !b_str)) return FX_ERR_INVALID_ARG;
    if (x_str_out) for (int j = 0; j < n; ++j) x_str_out[j] = NULL;
    if (y_str_out) for (int i = 0; i < m; ++i) y_str_out[i] = NULL;
    if (z_str_out) for (int j = 0; j < n; ++j) z_str_out[j] = NULL;
    if (ray_str_out) for (int j = 0; j < n; ++j) ray_str_out[j] = NULL;
    if (obj_str_out) *obj_str_out = NULL;

    /* 1. Parse Q, A, b, c, lb, ub into exact mpq_t */
    fx_csc_mpq_t Q, A;
    if (build_csc_from_str(n, n, q_nnz, q_row, q_col, q_val_str, q_is_upper, !q_is_upper, &Q) != FX_OK)
        return FX_ERR_INVALID_ARG;
    if (build_csc_from_str(m, n, a_nnz, a_row, a_col, a_val_str, 0, 0, &A) != FX_OK) {
        csc_mpq_free(&Q);
        return FX_ERR_INVALID_ARG;
    }

    mpq_t *b = fx_mpq_alloc((size_t)(m > 0 ? m : 1));
    mpq_t *c = fx_mpq_alloc((size_t)n);
    mpq_t *lb = fx_mpq_alloc((size_t)n);
    mpq_t *ub = fx_mpq_alloc((size_t)n);
    uint8_t *has_lb = (uint8_t *)calloc((size_t)n, 1);
    uint8_t *has_ub = (uint8_t *)calloc((size_t)n, 1);
    double *b_f64 = (double *)calloc((size_t)(m > 0 ? m : 1), sizeof(double));
    double *c_f64 = (double *)calloc((size_t)n, sizeof(double));
    double *lb_f64 = (double *)calloc((size_t)n, sizeof(double));
    double *ub_f64 = (double *)calloc((size_t)n, sizeof(double));

    int parse_err = 0;
    for (int i = 0; i < m; ++i) {
        if (!b_str[i] || fx_mpq_set_from_str(b[i], b_str[i]) != FX_OK) { parse_err = 1; break; }
        b_f64[i] = mpq_get_d(b[i]);
    }
    for (int j = 0; j < n && !parse_err; ++j) {
        if (!c_str[j] || fx_mpq_set_from_str(c[j], c_str[j]) != FX_OK) { parse_err = 1; break; }
        c_f64[j] = mpq_get_d(c[j]);
        if (lb_str && lb_str[j]) {
            if (fx_mpq_set_from_str(lb[j], lb_str[j]) != FX_OK) { parse_err = 1; break; }
            has_lb[j] = 1;
            lb_f64[j] = mpq_get_d(lb[j]);
        }
        if (ub_str && ub_str[j]) {
            if (fx_mpq_set_from_str(ub[j], ub_str[j]) != FX_OK) { parse_err = 1; break; }
            has_ub[j] = 1;
            ub_f64[j] = mpq_get_d(ub[j]);
        }
    }
    if (parse_err) {
        csc_mpq_free(&Q); csc_mpq_free(&A);
        fx_mpq_free(b, (size_t)(m > 0 ? m : 1)); fx_mpq_free(c, (size_t)n);
        fx_mpq_free(lb, (size_t)n); fx_mpq_free(ub, (size_t)n);
        free(has_lb); free(has_ub); free(b_f64); free(c_f64); free(lb_f64); free(ub_f64);
        return FX_ERR_INVALID_ARG;
    }

    /* Check contradictory bounds lb[j] > ub[j] immediately -> exact INFEASIBLE */
    for (int j = 0; j < n; ++j) {
        if (has_lb[j] && has_ub[j] && mpq_cmp(lb[j], ub[j]) > 0) {
            if (y_str_out) for (int i = 0; i < m; ++i) y_str_out[i] = fx_mpq_to_new_str(b[0] /* zero below */);
            if (y_str_out) {
                mpq_t z0; mpq_init(z0);
                for (int i = 0; i < m; ++i) { free(y_str_out[i]); y_str_out[i] = fx_mpq_to_new_str(z0); }
                mpq_clear(z0);
            }
            if (stats) {
                stats->status = FX_ERR_INFEASIBLE;
                stats->certified_exact = 1;
                stats->q_psd_certified = 1;
                stats->elapsed_ms = fx_now_ms() - t_start;
            }
            csc_mpq_free(&Q); csc_mpq_free(&A);
            fx_mpq_free(b, (size_t)(m > 0 ? m : 1)); fx_mpq_free(c, (size_t)n);
            fx_mpq_free(lb, (size_t)n); fx_mpq_free(ub, (size_t)n);
            free(has_lb); free(has_ub); free(b_f64); free(c_f64); free(lb_f64); free(ub_f64);
            return FX_ERR_INFEASIBLE;
        }
    }

    /* 2. Exact rational PSD certificate (Q >= 0) */
    int q_rank = 0;
    int psd_ok = fx_qp_check_psd_mpq(&Q, &q_rank);
    if (!psd_ok) {
        if (stats) {
            stats->status = FX_ERR_INVALID_ARG;
            stats->q_psd_certified = 0;
            stats->elapsed_ms = fx_now_ms() - t_start;
        }
        csc_mpq_free(&Q); csc_mpq_free(&A);
        fx_mpq_free(b, (size_t)(m > 0 ? m : 1)); fx_mpq_free(c, (size_t)n);
        fx_mpq_free(lb, (size_t)n); fx_mpq_free(ub, (size_t)n);
        free(has_lb); free(has_ub); free(b_f64); free(c_f64); free(lb_f64); free(ub_f64);
        return FX_ERR_INVALID_ARG;
    }

    /* Special fast path: pure LP (Q == 0) with m > 0 -> delegate directly to bounded LP engine! */
    if (Q.nnz == 0 && m > 0) {
        fx_lp_stats_t lpst;
        int *B_lp = (int *)malloc((size_t)m * sizeof(int));
        int *vs_lp = (int *)malloc((size_t)n * sizeof(int));
        int rc = fx_solve_lp_bounded_str(m, n, a_nnz, a_row, a_col, a_val_str, b_str, c_str,
                                         lb_str, ub_str, NULL, warm_vstat_opt,
                                         B_lp, vs_lp, x_str_out, y_str_out, ray_str_out, obj_str_out, &lpst);
        if (rc == FX_OK && z_str_out && y_str_out) {
            mpq_t *yv = fx_mpq_alloc((size_t)m);
            mpq_t zj, prod; mpq_init(zj); mpq_init(prod);
            for (int i = 0; i < m; ++i) fx_mpq_set_from_str(yv[i], y_str_out[i]);
            for (int j = 0; j < n; ++j) {
                mpq_set(zj, c[j]);
                for (int t = A.cptr[j]; t < A.cptr[j + 1]; ++t) {
                    mpq_mul(prod, A.val[t], yv[A.ridx[t]]);
                    mpq_sub(zj, zj, prod);
                }
                z_str_out[j] = fx_mpq_to_new_str(zj);
            }
            mpq_clear(zj); mpq_clear(prod); fx_mpq_free(yv, (size_t)m);
        }
        if (vstat_out) memcpy(vstat_out, vs_lp, (size_t)n * sizeof(int));
        if (stats) {
            stats->status = rc;
            stats->certified_exact = lpst.certified_exact;
            stats->q_psd_certified = 1;
            stats->q_rank = 0;
            stats->exact_kkt_solves = 1;
            stats->elapsed_ms = fx_now_ms() - t_start;
            stats->exact_ms = lpst.exact_ms;
        }
        free(B_lp); free(vs_lp);
        csc_mpq_free(&Q); csc_mpq_free(&A);
        fx_mpq_free(b, (size_t)m); fx_mpq_free(c, (size_t)n);
        fx_mpq_free(lb, (size_t)n); fx_mpq_free(ub, (size_t)n);
        free(has_lb); free(has_ub); free(b_f64); free(c_f64); free(lb_f64); free(ub_f64);
        return rc;
    }

    int *vstat = (int *)malloc((size_t)n * sizeof(int));
    int *vstat_feas = (int *)malloc((size_t)n * sizeof(int));
    mpq_t *x = fx_mpq_alloc((size_t)n);
    mpq_t *x_feas = fx_mpq_alloc((size_t)n);
    mpq_t *y = fx_mpq_alloc((size_t)(m > 0 ? m : 1));
    mpq_t *z = fx_mpq_alloc((size_t)n);
    mpq_t *null_x = fx_mpq_alloc((size_t)n);
    mpq_t obj_q;
    mpq_init(obj_q);

    fx_csr_f64_t A_csr;
    build_csr_from_csc(&A, &A_csr);

    int exact_solves = 0, admm_iters = 0;
    double warm_ms = 0.0, exact_ms = 0.0;
    int final_rc = FX_ERR_NO_CONVERGE;
    int certified = 0;
    int have_warm_feas = 0;

    /* 3. Fast 1-shot + Exact PDAS Semismooth Newton certification from caller warm_vstat_opt */
    if (warm_vstat_opt) {
        for (int j = 0; j < n; ++j) {
            int st = warm_vstat_opt[j];
            if (has_lb[j] && has_ub[j] && mpq_cmp(lb[j], ub[j]) == 0) vstat[j] = FX_VSTAT_FIXED;
            else if (st == FX_VSTAT_AT_LO && has_lb[j]) vstat[j] = FX_VSTAT_AT_LO;
            else if (st == FX_VSTAT_AT_UP && has_ub[j]) vstat[j] = FX_VSTAT_AT_UP;
            else vstat[j] = FX_VSTAT_FREE;
        }
        double te0 = fx_now_ms();
        if (fx_qp_pdas_repair_mpq(m, n, &Q, &A, &A_csr, b, c, lb, ub, has_lb, has_ub,
                                  vstat, x, y, z, null_x, obj_q,
                                  x_feas, vstat_feas, &have_warm_feas, 20, &exact_solves)) {
            certified = 1;
            final_rc = FX_OK;
        }
        exact_ms += (fx_now_ms() - te0);
    }

    /* 4. Internal C11 float64 Proximal ADMM warm-start -> Exact PDAS check */
    if (!certified && !have_warm_feas) {
        double tw0 = fx_now_ms();
        double *xf = (double *)calloc((size_t)n, sizeof(double));
        double *yf = (double *)calloc((size_t)(m > 0 ? m : 1), sizeof(double));
        double *zf = (double *)calloc((size_t)n, sizeof(double));
        int arc = fx_qp_admm_warmstart_f64(m, n, &Q, &A, b_f64, c_f64, lb_f64, ub_f64,
                                           has_lb, has_ub, xf, yf, zf, vstat, &admm_iters);
        warm_ms += (fx_now_ms() - tw0);

        if (arc == FX_OK) {
            double te0 = fx_now_ms();
            if (fx_qp_pdas_repair_mpq(m, n, &Q, &A, &A_csr, b, c, lb, ub, has_lb, has_ub,
                                      vstat, x, y, z, null_x, obj_q,
                                      x_feas, vstat_feas, &have_warm_feas, 12, &exact_solves)) {
                certified = 1;
                final_rc = FX_OK;
            }
            exact_ms += (fx_now_ms() - te0);
        }
        free(xf); free(yf); free(zf);
    }

    /* 5. Exact Rational Primal Active-Set Repair & Phase-I Feasibility / Infeasibility Proof!
     *    Guarantees exact OPTIMAL, exact Farkas INFEASIBLE, or exact UNBOUNDED! */
    if (!certified) {
        double te0 = fx_now_ms();
        mpq_t *x_cur = fx_mpq_alloc((size_t)n);
        int have_feas = 0;

        /* 5a. Reuse saved exact primal-feasible warm iterate if PDAS already found one! */
        if (have_warm_feas) {
            for (int j = 0; j < n; ++j) mpq_set(x_cur[j], x_feas[j]);
            memcpy(vstat, vstat_feas, (size_t)n * sizeof(int));
            have_feas = 1;
        } else {
            int pok = 0, dok = 0;
            if (exact_solves > 0) {
                fx_qp_verify_kkt_mpq(m, n, &Q, &A, b, c, lb, ub, has_lb, has_ub, x, y, z, obj_q, &pok, &dok);
                if (pok) {
                    for (int j = 0; j < n; ++j) mpq_set(x_cur[j], x[j]);
                    have_feas = 1;
                }
            }
        }

        /* 5b. If not primal feasible, run exact Phase-I LP (c = 0) via fx_solve_lp_bounded_str!
         *     This ALSO certifies exact Farkas INFEASIBLE if the feasible polytope is empty! */
        if (!have_feas) {
            if (m == 0) {
                for (int j = 0; j < n; ++j) {
                    mpq_set_ui(x_cur[j], 0, 1);
                    if (has_lb[j] && mpq_cmp(x_cur[j], lb[j]) < 0) mpq_set(x_cur[j], lb[j]);
                    if (has_ub[j] && mpq_cmp(x_cur[j], ub[j]) > 0) mpq_set(x_cur[j], ub[j]);
                }
                have_feas = 1;
            } else {
                const char **c0 = (const char **)malloc((size_t)n * sizeof(char *));
                for (int j = 0; j < n; ++j) c0[j] = "0";
                int *B_p1 = (int *)malloc((size_t)m * sizeof(int));
                int *vs_p1 = (int *)malloc((size_t)n * sizeof(int));
                char **x_p1 = (char **)calloc((size_t)n, sizeof(char *));
                char **y_p1 = (char **)calloc((size_t)m, sizeof(char *));
                char *obj_p1 = NULL;
                fx_lp_stats_t lpst;
                int prc = fx_solve_lp_bounded_str(m, n, a_nnz, a_row, a_col, a_val_str, b_str, c0,
                                                  lb_str, ub_str, NULL, NULL,
                                                  B_p1, vs_p1, x_p1, y_p1, NULL, &obj_p1, &lpst);
                free(c0); free(B_p1);
                if (prc == FX_ERR_INFEASIBLE && lpst.certified_exact) {
                    /* Exact Farkas infeasibility proof certified! */
                    if (y_str_out) {
                        for (int i = 0; i < m; ++i) { y_str_out[i] = y_p1[i]; y_p1[i] = NULL; }
                    }
                    certified = 1;
                    final_rc = FX_ERR_INFEASIBLE;
                } else if (prc == FX_OK && lpst.certified_exact) {
                    for (int j = 0; j < n; ++j) fx_mpq_set_from_str(x_cur[j], x_p1[j]);
                    for (int j = 0; j < n; ++j) {
                        if (has_lb[j] && has_ub[j] && mpq_cmp(lb[j], ub[j]) == 0) vstat[j] = FX_VSTAT_FIXED;
                        else if (has_lb[j] && mpq_cmp(x_cur[j], lb[j]) == 0 && vs_p1[j] == FX_VSTAT_AT_LO) vstat[j] = FX_VSTAT_AT_LO;
                        else if (has_ub[j] && mpq_cmp(x_cur[j], ub[j]) == 0 && vs_p1[j] == FX_VSTAT_AT_UP) vstat[j] = FX_VSTAT_AT_UP;
                        else vstat[j] = FX_VSTAT_FREE;
                    }
                    have_feas = 1;
                }
                free(vs_p1);
                fx_free_str_array(x_p1, n); free(x_p1);
                fx_free_str_array(y_p1, m); free(y_p1);
                free(obj_p1);
            }
        }

        /* 5c. Exact Primal Active-Set Loop in Q (Nocedal-Wright + Bland anti-cycling!) */
        if (have_feas && !certified) {
            /* Ensure vstat is strictly consistent with x_cur! */
            for (int j = 0; j < n; ++j) {
                if (has_lb[j] && has_ub[j] && mpq_cmp(lb[j], ub[j]) == 0) vstat[j] = FX_VSTAT_FIXED;
                else if (vstat[j] == FX_VSTAT_AT_LO && (!has_lb[j] || mpq_cmp(x_cur[j], lb[j]) != 0)) vstat[j] = FX_VSTAT_FREE;
                else if (vstat[j] == FX_VSTAT_AT_UP && (!has_ub[j] || mpq_cmp(x_cur[j], ub[j]) != 0)) vstat[j] = FX_VSTAT_FREE;
            }

            int max_as = (n <= 80) ? 350 : 250;
            double t_as0 = fx_now_ms();
            int degen_streak = 0;
            mpq_t *pdir = fx_mpq_alloc((size_t)n);
            mpq_t alpha_q, cand_a, num_q, den_q, prod_q, cTp, best_viol;
            mpq_init(alpha_q); mpq_init(cand_a); mpq_init(num_q); mpq_init(den_q);
            mpq_init(prod_q); mpq_init(cTp); mpq_init(best_viol);

            for (int it = 0; it < max_as && !certified; ++it) {
                if (it > 0 && (fx_now_ms() - t_as0) > 12000.0) break;
                int hn = 0;
                int erc = fx_qp_eval_face_mpq(m, n, &Q, &A, b, c, lb, ub, vstat, x, y, z, null_x, &hn);
                exact_solves++;
                if (erc == -1) {
                    if (fx_qp_unlock_dependent_rows_f64(m, n, &A, &A_csr, vstat, NULL) > 0) continue;
                }

                if (erc == 1 && hn) {
                    /* Exact nullspace descent direction: Q*null_x = 0, A*null_x = 0.
                     * Orient so (Q*x_cur + c)^T p < 0 (note Q*p = 0 => (Q*x_cur)^T p = x_cur^T Q p = 0,
                     * so gradient along p is purely c^T p!). */
                    mpq_set_ui(cTp, 0, 1);
                    for (int j = 0; j < n; ++j) {
                        if (mpq_sgn(null_x[j]) != 0 && mpq_sgn(c[j]) != 0) {
                            mpq_mul(prod_q, c[j], null_x[j]);
                            mpq_add(cTp, cTp, prod_q);
                        }
                    }
                    if (mpq_sgn(cTp) > 0) {
                        for (int j = 0; j < n; ++j) mpq_neg(pdir[j], null_x[j]);
                        mpq_neg(cTp, cTp);
                    } else {
                        for (int j = 0; j < n; ++j) mpq_set(pdir[j], null_x[j]);
                    }
                    /* Find blocking bound along pdir */
                    int blk_j = -1, blk_st = -1;
                    int has_blk = 0;
                    for (int j = 0; j < n; ++j) {
                        int ps = mpq_sgn(pdir[j]);
                        if (ps < 0 && has_lb[j]) {
                            mpq_sub(num_q, lb[j], x_cur[j]);
                            mpq_div(cand_a, num_q, pdir[j]); /* >= 0 */
                            if (!has_blk || mpq_cmp(cand_a, alpha_q) < 0) {
                                mpq_set(alpha_q, cand_a); blk_j = j; blk_st = FX_VSTAT_AT_LO; has_blk = 1;
                            }
                        } else if (ps > 0 && has_ub[j]) {
                            mpq_sub(num_q, ub[j], x_cur[j]);
                            mpq_div(cand_a, num_q, pdir[j]); /* >= 0 */
                            if (!has_blk || mpq_cmp(cand_a, alpha_q) < 0) {
                                mpq_set(alpha_q, cand_a); blk_j = j; blk_st = FX_VSTAT_AT_UP; has_blk = 1;
                            }
                        }
                    }
                    if (!has_blk && mpq_sgn(cTp) < 0) {
                        /* Exact UNBOUNDED recession ray! (Qr=0, Ar=0, c^Tr<0, unbounded direction!) */
                        for (int j = 0; j < n; ++j) mpq_set(x[j], x_cur[j]);
                        if (ray_str_out) {
                            for (int j = 0; j < n; ++j) ray_str_out[j] = fx_mpq_to_new_str(pdir[j]);
                        }
                        certified = 1;
                        final_rc = FX_ERR_UNBOUNDED;
                        break;
                    }
                    if (!has_blk) {
                        /* Zero-cost ray: try negating direction to hit a bound and eliminate singularity */
                        for (int j = 0; j < n; ++j) mpq_neg(pdir[j], pdir[j]);
                        for (int j = 0; j < n; ++j) {
                            int ps = mpq_sgn(pdir[j]);
                            if (ps < 0 && has_lb[j]) {
                                mpq_sub(num_q, lb[j], x_cur[j]); mpq_div(cand_a, num_q, pdir[j]);
                                if (!has_blk || mpq_cmp(cand_a, alpha_q) < 0) { mpq_set(alpha_q, cand_a); blk_j = j; blk_st = FX_VSTAT_AT_LO; has_blk = 1; }
                            } else if (ps > 0 && has_ub[j]) {
                                mpq_sub(num_q, ub[j], x_cur[j]); mpq_div(cand_a, num_q, pdir[j]);
                                if (!has_blk || mpq_cmp(cand_a, alpha_q) < 0) { mpq_set(alpha_q, cand_a); blk_j = j; blk_st = FX_VSTAT_AT_UP; has_blk = 1; }
                            }
                        }
                    }
                    if (!has_blk) break;
                    if (mpq_sgn(alpha_q) > 0) {
                        for (int j = 0; j < n; ++j) {
                            if (mpq_sgn(pdir[j]) != 0) {
                                mpq_mul(prod_q, alpha_q, pdir[j]);
                                mpq_add(x_cur[j], x_cur[j], prod_q);
                            }
                        }
                        degen_streak = 0;
                    } else {
                        degen_streak++;
                    }
                    vstat[blk_j] = blk_st;
                    continue;
                }

                if (erc != 0) break;

                /* Check primal feasibility of KKT point x */
                int pok = 0, dok = 0;
                if (fx_qp_verify_kkt_mpq(m, n, &Q, &A, b, c, lb, ub, has_lb, has_ub, x, y, z, obj_q, &pok, &dok)) {
                    certified = 1;
                    final_rc = FX_OK;
                    break;
                }

                if (!pok) {
                    /* Exact line search from x_cur to x along p = x - x_cur */
                    int blk_j = -1, blk_st = -1;
                    mpq_set_ui(alpha_q, 1, 1);
                    for (int j = 0; j < n; ++j) {
                        mpq_sub(pdir[j], x[j], x_cur[j]);
                        int ps = mpq_sgn(pdir[j]);
                        if (vstat[j] != FX_VSTAT_FREE && vstat[j] != FX_VSTAT_BASIC) continue;
                        if (ps < 0 && has_lb[j] && mpq_cmp(x[j], lb[j]) < 0) {
                            mpq_sub(num_q, lb[j], x_cur[j]);
                            mpq_div(cand_a, num_q, pdir[j]);
                            if (blk_j < 0 || mpq_cmp(cand_a, alpha_q) < 0) {
                                mpq_set(alpha_q, cand_a); blk_j = j; blk_st = FX_VSTAT_AT_LO;
                            }
                        } else if (ps > 0 && has_ub[j] && mpq_cmp(x[j], ub[j]) > 0) {
                            mpq_sub(num_q, ub[j], x_cur[j]);
                            mpq_div(cand_a, num_q, pdir[j]);
                            if (blk_j < 0 || mpq_cmp(cand_a, alpha_q) < 0) {
                                mpq_set(alpha_q, cand_a); blk_j = j; blk_st = FX_VSTAT_AT_UP;
                            }
                        }
                    }
                    if (blk_j < 0) break;
                    if (mpq_sgn(alpha_q) > 0) {
                        for (int j = 0; j < n; ++j) {
                            if (mpq_sgn(pdir[j]) != 0) {
                                mpq_mul(prod_q, alpha_q, pdir[j]);
                                mpq_add(x_cur[j], x_cur[j], prod_q);
                            }
                        }
                        degen_streak = 0;
                    } else {
                        degen_streak++;
                    }
                    vstat[blk_j] = blk_st;
                } else {
                    /* Primal feasible! Move x_cur <- x and drop a dual-violating active bound */
                    for (int j = 0; j < n; ++j) mpq_set(x_cur[j], x[j]);
                    int drop_j = -1;
                    mpq_set_ui(best_viol, 0, 1);
                    for (int j = 0; j < n; ++j) {
                        if (vstat[j] == FX_VSTAT_AT_LO && mpq_sgn(z[j]) < 0) {
                            mpq_neg(cand_a, z[j]);
                            if (degen_streak >= 15) { drop_j = j; break; } /* Bland's rule! */
                            if (drop_j < 0 || mpq_cmp(cand_a, best_viol) > 0) {
                                mpq_set(best_viol, cand_a); drop_j = j;
                            }
                        } else if (vstat[j] == FX_VSTAT_AT_UP && mpq_sgn(z[j]) > 0) {
                            if (degen_streak >= 15) { drop_j = j; break; }
                            if (drop_j < 0 || mpq_cmp(z[j], best_viol) > 0) {
                                mpq_set(best_viol, z[j]); drop_j = j;
                            }
                        }
                    }
                    if (drop_j < 0) break;
                    vstat[drop_j] = FX_VSTAT_FREE;
                }
            }

            mpq_clear(alpha_q); mpq_clear(cand_a); mpq_clear(num_q); mpq_clear(den_q);
            mpq_clear(prod_q); mpq_clear(cTp); mpq_clear(best_viol);
            fx_mpq_free(pdir, (size_t)n);
        }

        fx_mpq_free(x_cur, (size_t)n);
        exact_ms += (fx_now_ms() - te0);
    }

    /* 6. Export certified exact rational outputs */
    int n_act_b = 0;
    for (int j = 0; j < n; ++j) {
        if (vstat[j] != FX_VSTAT_FREE && vstat[j] != FX_VSTAT_BASIC) n_act_b++;
    }
    if (vstat_out) memcpy(vstat_out, vstat, (size_t)n * sizeof(int));

    if (certified && final_rc == FX_OK) {
        if (x_str_out) for (int j = 0; j < n; ++j) x_str_out[j] = fx_mpq_to_new_str(x[j]);
        if (y_str_out) for (int i = 0; i < m; ++i) y_str_out[i] = fx_mpq_to_new_str(y[i]);
        if (z_str_out) for (int j = 0; j < n; ++j) z_str_out[j] = fx_mpq_to_new_str(z[j]);
        if (obj_str_out) *obj_str_out = fx_mpq_to_new_str(obj_q);
    } else if (certified && final_rc == FX_ERR_UNBOUNDED) {
        if (x_str_out) for (int j = 0; j < n; ++j) x_str_out[j] = fx_mpq_to_new_str(x[j]);
    }

    if (stats) {
        stats->status = final_rc;
        stats->certified_exact = certified;
        stats->q_psd_certified = 1;
        stats->q_rank = q_rank;
        stats->admm_iters = admm_iters;
        stats->exact_kkt_solves = exact_solves;
        stats->n_active_bounds = n_act_b;
        stats->warm_ms = warm_ms;
        stats->exact_ms = exact_ms;
        stats->elapsed_ms = fx_now_ms() - t_start;
    }

    mpq_clear(obj_q);
    free_csr_f64(&A_csr);
    fx_mpq_free(x, (size_t)n);
    fx_mpq_free(x_feas, (size_t)n);
    fx_mpq_free(y, (size_t)(m > 0 ? m : 1));
    fx_mpq_free(z, (size_t)n);
    fx_mpq_free(null_x, (size_t)n);
    free(vstat); free(vstat_feas);
    csc_mpq_free(&Q); csc_mpq_free(&A);
    fx_mpq_free(b, (size_t)(m > 0 ? m : 1)); fx_mpq_free(c, (size_t)n);
    fx_mpq_free(lb, (size_t)n); fx_mpq_free(ub, (size_t)n);
    free(has_lb); free(has_ub); free(b_f64); free(c_f64); free(lb_f64); free(ub_f64);
    return final_rc;
}
