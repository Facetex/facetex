/*
 * FacetEx v4.4 — Engine 7: Native C11 Exact Finite-Field (F_p) Elimination,
 *                          Nullstellensatz Refutation & Binary Parity-Lock Engine
 * ==============================================================================
 * Zero-float, zero-UB, ASan/UBSan-clean C11 implementation supporting:
 *   - 64-bit bit-packed XOR Gauss-Jordan RREF fast path for p == 2,
 *   - Exact overflow-free modular Gauss-Jordan RREF for any prime 2 < p < 2^30,
 *   - Full row-combination tracker T (T * A == M, T * b == rhs mod p) producing:
 *       (a) Self-verified F_p Farkas/Nullstellensatz refutations y^T A == 0, y^T b == 1 (mod p),
 *       (b) Exact unit deductions x_j == v (mod p) with per-deduction proof vectors,
 *       (c) Exact binary 2-variable parity locks x_j + x_k == r (mod 2) with proof vectors,
 *       (d) Elimination-order projected congruences on suffix variables [elim_prefix..n-1]
 *           for automatic LP/SOS |><| Mod-p bridge discovery without user hints.
 */

#ifndef FACETEX_BUILD_DLL
#define FACETEX_BUILD_DLL
#endif
#include "facetex.h"

#include <stdlib.h>
#include <string.h>

static int fx_is_prime_i64(int64_t p) {
    if (p < 2) return 0;
    if (p == 2 || p == 3) return 1;
    if ((p & 1) == 0 || (p % 3) == 0) return 0;
    for (int64_t d = 5; d <= p / d; d += 6) {
        if ((p % d) == 0 || (p % (d + 2)) == 0) return 0;
    }
    return 1;
}

static inline uint64_t fx_mod_norm(int64_t v, uint64_t p) {
    int64_t ps = (int64_t)p;
    int64_t r = v % ps;
    if (r < 0) r += ps;
    return (uint64_t)r;
}

static uint64_t fx_mod_pow(uint64_t base, uint64_t exp, uint64_t p) {
    uint64_t res = 1;
    base %= p;
    while (exp > 0) {
        if (exp & 1ULL) res = (res * base) % p;
        base = (base * base) % p;
        exp >>= 1;
    }
    return res;
}

static inline uint64_t fx_mod_inv(uint64_t a, uint64_t p) {
    /* p is prime and 0 < a < p < 2^30, so a*a < 2^60 fits safely in uint64_t. */
    return fx_mod_pow(a % p, p - 2ULL, p);
}

static inline int fx_popcount_u64(uint64_t x) {
    int c = 0;
    while (x) {
        x &= (x - 1ULL);
        c++;
    }
    return c;
}

static inline int fx_ctz_u64(uint64_t x) {
    int c = 0;
    while ((x & 1ULL) == 0ULL) {
        x >>= 1;
        c++;
    }
    return c;
}

/* Self-verify refutation vector y against the original COO system over F_p. */
static int fx_verify_refutation_orig(
    int m, int n, uint64_t p, int nnz,
    const int *a_row, const int *a_col, const int64_t *a_val,
    const int64_t *b, const int64_t *cert_y)
{
    uint64_t *yA = NULL;
    if (n > 0) {
        yA = (uint64_t *)calloc((size_t)n, sizeof(uint64_t));
        if (!yA) return 0;
    }
    for (int k = 0; k < nnz; k++) {
        uint64_t yr = (uint64_t)cert_y[a_row[k]];
        if (yr == 0) continue;
        uint64_t av = fx_mod_norm(a_val[k], p);
        yA[a_col[k]] = (yA[a_col[k]] + yr * av) % p;
    }
    for (int j = 0; j < n; j++) {
        if (yA[j] != 0) {
            free(yA);
            return 0;
        }
    }
    free(yA);

    uint64_t yb = 0;
    for (int i = 0; i < m; i++) {
        uint64_t yr = (uint64_t)cert_y[i];
        if (yr == 0) continue;
        uint64_t bi = fx_mod_norm(b[i], p);
        yb = (yb + yr * bi) % p;
    }
    return (yb == 1ULL) ? 1 : 0;
}

/* 64-bit bit-packed GF(2) Gauss-Jordan RREF + proof tracker. */
static int fx_mod2_rref_impl(
    int m, int n, int nnz,
    const int *a_row, const int *a_col, const int64_t *a_val,
    const int64_t *b, int elim_prefix,
    int64_t *cert_y_out, int64_t *x_part_out,
    int *unit_col_out, int64_t *unit_val_out, int64_t *unit_cert_y_out,
    int *pair_col1_out, int *pair_col2_out, int *pair_rhs_out, int64_t *pair_cert_y_out,
    int max_proj, int64_t *proj_A_out, int64_t *proj_b_out, int64_t *proj_cert_y_out,
    fx_modp_stats_t *stats)
{
    const size_t n_words = (size_t)((n + 1 + 63) / 64);
    const size_t m_words = (size_t)((m + 63) / 64);
    uint64_t *M = (uint64_t *)calloc((size_t)m * n_words, sizeof(uint64_t));
    uint64_t *T = (uint64_t *)calloc((size_t)m * m_words, sizeof(uint64_t));
    int *piv_col = (int *)malloc((size_t)m * sizeof(int));
    if (!M || !T || !piv_col) {
        free(M); free(T); free(piv_col);
        return FX_ERR_ALLOC;
    }

    /* Load COO A (XOR duplicates) and RHS b into bit n; initialize T = I_m. */
    for (int k = 0; k < nnz; k++) {
        if ((a_val[k] & 1LL) != 0) {
            int r = a_row[k];
            int c = a_col[k];
            M[(size_t)r * n_words + (size_t)(c >> 6)] ^= (1ULL << (c & 63));
        }
    }
    for (int i = 0; i < m; i++) {
        if ((b[i] & 1LL) != 0) {
            M[(size_t)i * n_words + (size_t)(n >> 6)] ^= (1ULL << (n & 63));
        }
        T[(size_t)i * m_words + (size_t)(i >> 6)] = (1ULL << (i & 63));
        piv_col[i] = -1;
    }

    /* Gauss-Jordan RREF in column order 0..n-1 (elim_prefix columns are naturally first). */
    int rank = 0;
    for (int col = 0; col < n && rank < m; col++) {
        size_t widx = (size_t)(col >> 6);
        uint64_t bit = 1ULL << (col & 63);
        int found = -1;
        for (int r = rank; r < m; r++) {
            if (M[(size_t)r * n_words + widx] & bit) {
                found = r;
                break;
            }
        }
        if (found < 0) continue;

        if (found != rank) {
            uint64_t *mr1 = M + (size_t)rank * n_words;
            uint64_t *mr2 = M + (size_t)found * n_words;
            for (size_t w = 0; w < n_words; w++) {
                uint64_t tmp = mr1[w]; mr1[w] = mr2[w]; mr2[w] = tmp;
            }
            uint64_t *tr1 = T + (size_t)rank * m_words;
            uint64_t *tr2 = T + (size_t)found * m_words;
            for (size_t w = 0; w < m_words; w++) {
                uint64_t tmp = tr1[w]; tr1[w] = tr2[w]; tr2[w] = tmp;
            }
        }

        const uint64_t *mpiv = M + (size_t)rank * n_words;
        const uint64_t *tpiv = T + (size_t)rank * m_words;
        for (int i = 0; i < m; i++) {
            if (i == rank) continue;
            uint64_t *mi = M + (size_t)i * n_words;
            if (mi[widx] & bit) {
                for (size_t w = 0; w < n_words; w++) mi[w] ^= mpiv[w];
                uint64_t *ti = T + (size_t)i * m_words;
                for (size_t w = 0; w < m_words; w++) ti[w] ^= tpiv[w];
            }
        }
        piv_col[rank] = col;
        rank++;
    }

    stats->rank = rank;
    stats->used_bitpack = 1;

    /* Check for 0 * x == 1 (mod 2) in rows rank..m-1. */
    const size_t rhs_w = (size_t)(n >> 6);
    const uint64_t rhs_bit = 1ULL << (n & 63);
    int bad_row = -1;
    for (int r = rank; r < m; r++) {
        if (M[(size_t)r * n_words + rhs_w] & rhs_bit) {
            bad_row = r;
            break;
        }
    }

    if (bad_row >= 0) {
        int64_t *tmp_y = (int64_t *)calloc((size_t)m, sizeof(int64_t));
        if (!tmp_y) {
            free(M); free(T); free(piv_col);
            return FX_ERR_ALLOC;
        }
        const uint64_t *tb = T + (size_t)bad_row * m_words;
        for (int i = 0; i < m; i++) {
            tmp_y[i] = (int64_t)((tb[i >> 6] >> (i & 63)) & 1ULL);
        }
        if (!fx_verify_refutation_orig(m, n, 2ULL, nnz, a_row, a_col, a_val, b, tmp_y)) {
            free(tmp_y); free(M); free(T); free(piv_col);
            return FX_ERR_NO_CONVERGE;
        }
        if (cert_y_out) memcpy(cert_y_out, tmp_y, (size_t)m * sizeof(int64_t));
        free(tmp_y);
        stats->is_infeasible = 1;
        free(M); free(T); free(piv_col);
        return FX_OK;
    }

    /* Feasible over GF(2): extract particular solution, units, binary pair locks, projections. */
    stats->is_infeasible = 0;
    if (x_part_out && n > 0) {
        memset(x_part_out, 0, (size_t)n * sizeof(int64_t));
        for (int r = 0; r < rank; r++) {
            int pc = piv_col[r];
            x_part_out[pc] = (int64_t)((M[(size_t)r * n_words + rhs_w] >> (n & 63)) & 1ULL);
        }
    }

    int n_units = 0;
    int n_pairs = 0;
    int n_proj = 0;
    const int n_tail = n - elim_prefix;
    const size_t full_var_words = (size_t)(n >> 6);
    const uint64_t tail_mask = (n & 63) ? ((1ULL << (n & 63)) - 1ULL) : 0ULL;

    for (int r = 0; r < rank; r++) {
        const uint64_t *mr = M + (size_t)r * n_words;
        const uint64_t *tr = T + (size_t)r * m_words;
        int rhs_val = (int)((mr[rhs_w] >> (n & 63)) & 1ULL);

        /* Count nonzeros strictly among variable bits 0..n-1 and capture up to 2 columns. */
        int cnt = 0;
        int c1 = -1, c2 = -1;
        for (size_t w = 0; w <= full_var_words && w < n_words; w++) {
            uint64_t word = mr[w];
            if (w == full_var_words) word &= tail_mask;
            if (!word) continue;
            int pc = fx_popcount_u64(word);
            if (cnt + pc <= 2) {
                uint64_t tmp = word;
                while (tmp) {
                    int bpos = fx_ctz_u64(tmp);
                    int col_idx = (int)(w << 6) + bpos;
                    if (c1 < 0) c1 = col_idx;
                    else c2 = col_idx;
                    tmp &= (tmp - 1ULL);
                }
            }
            cnt += pc;
            if (cnt > 2) break;
        }

        if (cnt == 1) {
            if (unit_col_out) unit_col_out[n_units] = c1;
            if (unit_val_out) unit_val_out[n_units] = (int64_t)rhs_val;
            if (unit_cert_y_out) {
                int64_t *dst = unit_cert_y_out + (size_t)n_units * (size_t)m;
                for (int i = 0; i < m; i++) {
                    dst[i] = (int64_t)((tr[i >> 6] >> (i & 63)) & 1ULL);
                }
            }
            n_units++;
        } else if (cnt == 2) {
            if (pair_col1_out) pair_col1_out[n_pairs] = c1;
            if (pair_col2_out) pair_col2_out[n_pairs] = c2;
            if (pair_rhs_out) pair_rhs_out[n_pairs] = rhs_val;
            if (pair_cert_y_out) {
                int64_t *dst = pair_cert_y_out + (size_t)n_pairs * (size_t)m;
                for (int i = 0; i < m; i++) {
                    dst[i] = (int64_t)((tr[i >> 6] >> (i & 63)) & 1ULL);
                }
            }
            n_pairs++;
        }

        if (max_proj > 0 && n_proj < max_proj && piv_col[r] >= elim_prefix && n_tail > 0) {
            if (proj_A_out) {
                int64_t *dstA = proj_A_out + (size_t)n_proj * (size_t)n_tail;
                for (int j = 0; j < n_tail; j++) {
                    int col = elim_prefix + j;
                    dstA[j] = (int64_t)((mr[col >> 6] >> (col & 63)) & 1ULL);
                }
            }
            if (proj_b_out) proj_b_out[n_proj] = (int64_t)rhs_val;
            if (proj_cert_y_out) {
                int64_t *dstY = proj_cert_y_out + (size_t)n_proj * (size_t)m;
                for (int i = 0; i < m; i++) {
                    dstY[i] = (int64_t)((tr[i >> 6] >> (i & 63)) & 1ULL);
                }
            }
            n_proj++;
        }
    }

    stats->n_units = n_units;
    stats->n_pairs = n_pairs;
    stats->n_projected = n_proj;
    free(M); free(T); free(piv_col);
    return FX_OK;
}

/* General odd-prime F_p Gauss-Jordan RREF + proof tracker (2 < p < 2^30). */
static int fx_modp_odd_rref_impl(
    int m, int n, uint64_t p, int nnz,
    const int *a_row, const int *a_col, const int64_t *a_val,
    const int64_t *b, int elim_prefix,
    int64_t *cert_y_out, int64_t *x_part_out,
    int *unit_col_out, int64_t *unit_val_out, int64_t *unit_cert_y_out,
    int max_proj, int64_t *proj_A_out, int64_t *proj_b_out, int64_t *proj_cert_y_out,
    fx_modp_stats_t *stats)
{
    const size_t stride = (size_t)(n + 1);
    uint64_t *M = (uint64_t *)calloc((size_t)m * stride, sizeof(uint64_t));
    uint64_t *T = (uint64_t *)calloc((size_t)m * (size_t)m, sizeof(uint64_t));
    int *piv_col = (int *)malloc((size_t)m * sizeof(int));
    if (!M || !T || !piv_col) {
        free(M); free(T); free(piv_col);
        return FX_ERR_ALLOC;
    }

    for (int k = 0; k < nnz; k++) {
        size_t idx = (size_t)a_row[k] * stride + (size_t)a_col[k];
        M[idx] = (M[idx] + fx_mod_norm(a_val[k], p)) % p;
    }
    for (int i = 0; i < m; i++) {
        M[(size_t)i * stride + (size_t)n] = fx_mod_norm(b[i], p);
        T[(size_t)i * (size_t)m + (size_t)i] = 1ULL;
        piv_col[i] = -1;
    }

    int rank = 0;
    for (int col = 0; col < n && rank < m; col++) {
        int found = -1;
        for (int r = rank; r < m; r++) {
            if (M[(size_t)r * stride + (size_t)col] != 0ULL) {
                found = r;
                break;
            }
        }
        if (found < 0) continue;

        if (found != rank) {
            uint64_t *mr1 = M + (size_t)rank * stride;
            uint64_t *mr2 = M + (size_t)found * stride;
            for (size_t j = 0; j < stride; j++) {
                uint64_t tmp = mr1[j]; mr1[j] = mr2[j]; mr2[j] = tmp;
            }
            uint64_t *tr1 = T + (size_t)rank * (size_t)m;
            uint64_t *tr2 = T + (size_t)found * (size_t)m;
            for (int j = 0; j < m; j++) {
                uint64_t tmp = tr1[j]; tr1[j] = tr2[j]; tr2[j] = tmp;
            }
        }

        uint64_t *mpiv = M + (size_t)rank * stride;
        uint64_t *tpiv = T + (size_t)rank * (size_t)m;
        uint64_t inv = fx_mod_inv(mpiv[col], p);
        if (inv != 1ULL) {
            for (size_t j = (size_t)col; j < stride; j++) {
                if (mpiv[j]) mpiv[j] = (mpiv[j] * inv) % p;
            }
            for (int j = 0; j < m; j++) {
                if (tpiv[j]) tpiv[j] = (tpiv[j] * inv) % p;
            }
        }

        for (int i = 0; i < m; i++) {
            if (i == rank) continue;
            uint64_t *mi = M + (size_t)i * stride;
            uint64_t fac = mi[col];
            if (fac == 0ULL) continue;
            for (size_t j = (size_t)col; j < stride; j++) {
                uint64_t prod = (fac * mpiv[j]) % p;
                mi[j] = (mi[j] >= prod) ? (mi[j] - prod) : (mi[j] + p - prod);
            }
            uint64_t *ti = T + (size_t)i * (size_t)m;
            for (int j = 0; j < m; j++) {
                if (tpiv[j] == 0ULL) continue;
                uint64_t prod = (fac * tpiv[j]) % p;
                ti[j] = (ti[j] >= prod) ? (ti[j] - prod) : (ti[j] + p - prod);
            }
        }
        piv_col[rank] = col;
        rank++;
    }

    stats->rank = rank;
    stats->used_bitpack = 0;

    int bad_row = -1;
    for (int r = rank; r < m; r++) {
        if (M[(size_t)r * stride + (size_t)n] != 0ULL) {
            bad_row = r;
            break;
        }
    }

    if (bad_row >= 0) {
        int64_t *tmp_y = (int64_t *)calloc((size_t)m, sizeof(int64_t));
        if (!tmp_y) {
            free(M); free(T); free(piv_col);
            return FX_ERR_ALLOC;
        }
        uint64_t inv_rhs = fx_mod_inv(M[(size_t)bad_row * stride + (size_t)n], p);
        const uint64_t *tb = T + (size_t)bad_row * (size_t)m;
        for (int i = 0; i < m; i++) {
            tmp_y[i] = (int64_t)((tb[i] * inv_rhs) % p);
        }
        if (!fx_verify_refutation_orig(m, n, p, nnz, a_row, a_col, a_val, b, tmp_y)) {
            free(tmp_y); free(M); free(T); free(piv_col);
            return FX_ERR_NO_CONVERGE;
        }
        if (cert_y_out) memcpy(cert_y_out, tmp_y, (size_t)m * sizeof(int64_t));
        free(tmp_y);
        stats->is_infeasible = 1;
        free(M); free(T); free(piv_col);
        return FX_OK;
    }

    stats->is_infeasible = 0;
    if (x_part_out && n > 0) {
        memset(x_part_out, 0, (size_t)n * sizeof(int64_t));
        for (int r = 0; r < rank; r++) {
            x_part_out[piv_col[r]] = (int64_t)M[(size_t)r * stride + (size_t)n];
        }
    }

    int n_units = 0;
    int n_proj = 0;
    const int n_tail = n - elim_prefix;

    for (int r = 0; r < rank; r++) {
        const uint64_t *mr = M + (size_t)r * stride;
        const uint64_t *tr = T + (size_t)r * (size_t)m;
        int cnt = 0;
        int c1 = -1;
        for (int j = 0; j < n; j++) {
            if (mr[j] != 0ULL) {
                cnt++;
                c1 = j;
                if (cnt > 1) break;
            }
        }
        if (cnt == 1) {
            if (unit_col_out) unit_col_out[n_units] = c1;
            if (unit_val_out) unit_val_out[n_units] = (int64_t)mr[n];
            if (unit_cert_y_out) {
                int64_t *dst = unit_cert_y_out + (size_t)n_units * (size_t)m;
                for (int i = 0; i < m; i++) dst[i] = (int64_t)tr[i];
            }
            n_units++;
        }
        if (max_proj > 0 && n_proj < max_proj && piv_col[r] >= elim_prefix && n_tail > 0) {
            if (proj_A_out) {
                int64_t *dstA = proj_A_out + (size_t)n_proj * (size_t)n_tail;
                for (int j = 0; j < n_tail; j++) {
                    dstA[j] = (int64_t)mr[elim_prefix + j];
                }
            }
            if (proj_b_out) proj_b_out[n_proj] = (int64_t)mr[n];
            if (proj_cert_y_out) {
                int64_t *dstY = proj_cert_y_out + (size_t)n_proj * (size_t)m;
                for (int i = 0; i < m; i++) dstY[i] = (int64_t)tr[i];
            }
            n_proj++;
        }
    }

    stats->n_units = n_units;
    stats->n_pairs = 0;
    stats->n_projected = n_proj;
    free(M); free(T); free(piv_col);
    return FX_OK;
}

FX_API int fx_modp_rref_and_cert(
    int m, int n, int64_t p,
    int nnz,
    const int *a_row,
    const int *a_col,
    const int64_t *a_val,
    const int64_t *b,
    int elim_prefix,
    int64_t *cert_y_out,
    int64_t *x_part_out,
    int *unit_col_out,
    int64_t *unit_val_out,
    int64_t *unit_cert_y_out,
    int *pair_col1_out,
    int *pair_col2_out,
    int *pair_rhs_out,
    int64_t *pair_cert_y_out,
    int max_proj,
    int64_t *proj_A_out,
    int64_t *proj_b_out,
    int64_t *proj_cert_y_out,
    fx_modp_stats_t *stats)
{
    double t0 = fx_now_ms();
    fx_modp_stats_t local_stats;
    memset(&local_stats, 0, sizeof(local_stats));

    if (m < 0 || n < 0 || nnz < 0 || elim_prefix < 0 || elim_prefix > n || max_proj < 0) {
        local_stats.status = FX_ERR_INVALID_ARG;
        if (stats) *stats = local_stats;
        return FX_ERR_INVALID_ARG;
    }
    if (p < 2 || p > 1073741823LL || !fx_is_prime_i64(p)) {
        local_stats.status = FX_ERR_INVALID_ARG;
        if (stats) *stats = local_stats;
        return FX_ERR_INVALID_ARG;
    }
    if ((nnz > 0 && (!a_row || !a_col || !a_val)) || (m > 0 && !b)) {
        local_stats.status = FX_ERR_INVALID_ARG;
        if (stats) *stats = local_stats;
        return FX_ERR_INVALID_ARG;
    }
    for (int k = 0; k < nnz; k++) {
        if (a_row[k] < 0 || a_row[k] >= m || a_col[k] < 0 || a_col[k] >= n) {
            local_stats.status = FX_ERR_INVALID_ARG;
            if (stats) *stats = local_stats;
            return FX_ERR_INVALID_ARG;
        }
    }

    if (m == 0) {
        if (x_part_out && n > 0) memset(x_part_out, 0, (size_t)n * sizeof(int64_t));
        local_stats.status = FX_OK;
        local_stats.used_bitpack = (p == 2) ? 1 : 0;
        local_stats.elapsed_ms = fx_now_ms() - t0;
        if (stats) *stats = local_stats;
        return FX_OK;
    }

    if (n == 0) {
        uint64_t pu = (uint64_t)p;
        int bad = -1;
        for (int i = 0; i < m; i++) {
            if (fx_mod_norm(b[i], pu) != 0ULL) {
                bad = i;
                break;
            }
        }
        if (bad >= 0) {
            local_stats.is_infeasible = 1;
            if (cert_y_out) {
                memset(cert_y_out, 0, (size_t)m * sizeof(int64_t));
                cert_y_out[bad] = (int64_t)fx_mod_inv(fx_mod_norm(b[bad], pu), pu);
            }
        }
        local_stats.status = FX_OK;
        local_stats.used_bitpack = (p == 2) ? 1 : 0;
        local_stats.elapsed_ms = fx_now_ms() - t0;
        if (stats) *stats = local_stats;
        return FX_OK;
    }

    int rc;
    if (p == 2) {
        rc = fx_mod2_rref_impl(
            m, n, nnz, a_row, a_col, a_val, b, elim_prefix,
            cert_y_out, x_part_out,
            unit_col_out, unit_val_out, unit_cert_y_out,
            pair_col1_out, pair_col2_out, pair_rhs_out, pair_cert_y_out,
            max_proj, proj_A_out, proj_b_out, proj_cert_y_out,
            &local_stats);
    } else {
        rc = fx_modp_odd_rref_impl(
            m, n, (uint64_t)p, nnz, a_row, a_col, a_val, b, elim_prefix,
            cert_y_out, x_part_out,
            unit_col_out, unit_val_out, unit_cert_y_out,
            max_proj, proj_A_out, proj_b_out, proj_cert_y_out,
            &local_stats);
    }

    local_stats.status = rc;
    local_stats.elapsed_ms = fx_now_ms() - t0;
    if (stats) *stats = local_stats;
    return rc;
}
