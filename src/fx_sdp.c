#define FACETEX_BUILD_DLL
#include "facetex.h"

#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * Internal GMP Helpers
 * ========================================================================== */

static mpz_t *fx_mpz_alloc(size_t count) {
    if (count == 0) count = 1;
    mpz_t *arr = (mpz_t *)malloc(count * sizeof(mpz_t));
    if (!arr) return NULL;
    for (size_t i = 0; i < count; ++i) {
        mpz_init(arr[i]);
    }
    return arr;
}

static void fx_mpz_free(mpz_t *arr, size_t count) {
    if (!arr) return;
    if (count == 0) count = 1;
    for (size_t i = 0; i < count; ++i) {
        mpz_clear(arr[i]);
    }
    free(arr);
}

static void eval_quad_form_mpq(int n, const mpq_t *X, const mpq_t *v, mpq_t out) {
    mpq_t prod, term;
    mpq_init(prod);
    mpq_init(term);
    mpq_set_ui(out, 0, 1);

    for (int i = 0; i < n; ++i) {
        if (mpq_sgn(v[i]) == 0) continue;
        if (mpq_sgn(X[(size_t)i * n + i]) != 0) {
            mpq_mul(prod, v[i], v[i]);
            mpq_mul(term, X[(size_t)i * n + i], prod);
            mpq_add(out, out, term);
        }
        for (int j = i + 1; j < n; ++j) {
            if (mpq_sgn(v[j]) == 0 || mpq_sgn(X[(size_t)i * n + j]) == 0) continue;
            mpq_mul(prod, v[i], v[j]);
            mpq_mul(term, X[(size_t)i * n + j], prod);
            mpq_add(term, term, term);
            mpq_add(out, out, term);
        }
    }

    mpq_clear(prod);
    mpq_clear(term);
}

static void swap_active_sym_mpz(int n, mpz_t *A, int *perm, int k, int p) {
    if (k == p) return;
    int tp = perm[k];
    perm[k] = perm[p];
    perm[p] = tp;

    /* Swap rows k and p across all columns 0..n-1 (includes L-history cols 0..k-1) */
    mpz_t *rk = A + (size_t)k * n;
    mpz_t *rp = A + (size_t)p * n;
    for (int c = 0; c < n; ++c) {
        mpz_swap(rk[c], rp[c]);
    }
    /* Swap cols k and p ONLY across active rows k..n-1 (leaves L-history untouched) */
    for (int r = k; r < n; ++r) {
        mpz_swap(A[(size_t)r * n + k], A[(size_t)r * n + p]);
    }
}

static void swap_active_sym_mpq(int n, mpq_t *W, mpq_t *L, int *perm, int k, int p) {
    if (k == p) return;
    int tp = perm[k];
    perm[k] = perm[p];
    perm[p] = tp;

    mpq_t *wk = W + (size_t)k * n;
    mpq_t *wp = W + (size_t)p * n;
    for (int c = k; c < n; ++c) {
        mpq_swap(wk[c], wp[c]);
    }
    for (int r = k; r < n; ++r) {
        mpq_swap(W[(size_t)r * n + k], W[(size_t)r * n + p]);
    }
    mpq_t *lk = L + (size_t)k * n;
    mpq_t *lp = L + (size_t)p * n;
    for (int c = 0; c < k; ++c) {
        mpq_swap(lk[c], lp[c]);
    }
}

/* ============================================================================
 * ENGINE 6A: Exact Zero-Square-Root O(n^3) Pivoted Congruence LDL^T Certifier
 *   P^T X P = L diag(D) L^T  (or exact rational witness v^T X v < 0)
 * ========================================================================== */

#define FX_SDP_BAREISS_MAX_LCM_BITS 8192

FX_API int fx_sdp_certify_psd_ldl_str(
    int n,
    const char *const *X_upper_str,
    int export_factors,
    int *perm_out,
    char **L_lower_str_out,
    char **D_str_out,
    char **witness_v_str_out,
    char **vXv_str_out,
    fx_sdp_ldl_stats_t *stats)
{
    const double t0 = fx_now_ms();
    if (stats) {
        memset(stats, 0, sizeof(*stats));
    }
    if (n < 0 || (n > 0 && !X_upper_str)) {
        if (stats) stats->status = FX_ERR_INVALID_ARG;
        return FX_ERR_INVALID_ARG;
    }
    if (n == 0) {
        if (stats) {
            stats->status = FX_OK;
            stats->is_psd = 1;
            stats->is_pd = 1;
            stats->rank = 0;
            stats->used_bareiss = 1;
            stats->fail_reason = FX_SDP_OK_PSD;
            stats->elapsed_ms = fx_now_ms() - t0;
        }
        return FX_OK;
    }

    const size_t nn = (size_t)n * (size_t)n;
    mpq_t *X = fx_mpq_alloc(nn);
    int *perm = (int *)malloc((size_t)n * sizeof(int));
    if (!X || !perm) {
        fx_mpq_free(X, nn);
        free(perm);
        if (stats) stats->status = FX_ERR_ALLOC;
        return FX_ERR_ALLOC;
    }
    for (int i = 0; i < n; ++i) perm[i] = i;

    /* Parse upper triangle and compute global denominator LCM for Bareiss decision */
    mpz_t G;
    mpz_init_set_ui(G, 1);
    int use_bareiss = 1;
    size_t idx = 0;
    for (int i = 0; i < n; ++i) {
        for (int j = i; j < n; ++j) {
            if (fx_mpq_set_from_str(X[(size_t)i * n + j], X_upper_str[idx++]) != FX_OK) {
                mpz_clear(G);
                fx_mpq_free(X, nn);
                free(perm);
                if (stats) stats->status = FX_ERR_INVALID_ARG;
                return FX_ERR_INVALID_ARG;
            }
            if (j != i) {
                mpq_set(X[(size_t)j * n + i], X[(size_t)i * n + j]);
            }
            if (use_bareiss) {
                mpz_lcm(G, G, mpq_denref(X[(size_t)i * n + j]));
                if (mpz_sizeinbase(G, 2) > FX_SDP_BAREISS_MAX_LCM_BITS) {
                    use_bareiss = 0;
                }
            }
        }
    }

    const double t_fac0 = fx_now_ms();
    int is_psd = 1;
    int fail_reason = FX_SDP_OK_PSD;
    int fail_i = -1, fail_j = -1, fail_sign = 0;
    int rank = 0;
    int max_piv_bits = 0;
    int rc = FX_OK;

    if (use_bareiss) {
        /* --------------------------------------------------------------------
         * Fast Path: Fraction-Free Symmetric Bareiss LDL^T over Z (0 inner GCDs)
         *   A^{(0)} = G * X in Z^{n x n},  p_{-1} = 1
         *   A^{(k+1)}_{ij} = (p_k * A^{(k)}_{ij} - A^{(k)}_{ik} * A^{(k)}_{kj}) / p_{k-1}
         *   D_t = p_t / (G * p_{t-1}),   L_{i,t} = A^{(t)}_{i,t} / p_t  (i > t)
         * ------------------------------------------------------------------ */
        mpz_t *A = fx_mpz_alloc(nn);
        mpz_t *pivs = fx_mpz_alloc((size_t)n);
        if (!A || !pivs) {
            fx_mpz_free(A, nn);
            fx_mpz_free(pivs, (size_t)n);
            mpz_clear(G);
            fx_mpq_free(X, nn);
            free(perm);
            if (stats) stats->status = FX_ERR_ALLOC;
            return FX_ERR_ALLOC;
        }

        mpz_t t1, scale;
        mpz_init(t1);
        mpz_init(scale);
        for (int i = 0; i < n; ++i) {
            for (int j = i; j < n; ++j) {
                const mpq_t *qij = &X[(size_t)i * n + j];
                if (mpq_sgn(*qij) == 0) {
                    mpz_set_ui(A[(size_t)i * n + j], 0);
                } else {
                    mpz_divexact(scale, G, mpq_denref(*qij));
                    mpz_mul(A[(size_t)i * n + j], mpq_numref(*qij), scale);
                }
                if (j != i) {
                    mpz_set(A[(size_t)j * n + i], A[(size_t)i * n + j]);
                }
            }
        }

        for (int k = 0; k < n; ++k) {
            /* 1. Immediate negative diagonal detection */
            for (int i = k; i < n; ++i) {
                if (mpz_sgn(A[(size_t)i * n + i]) < 0) {
                    is_psd = 0;
                    fail_reason = FX_SDP_FAIL_NEG_DIAG;
                    fail_i = i;
                    rank = k;
                    break;
                }
            }
            if (!is_psd) break;

            /* 2. Markowitz min-degree + min-bitsize positive diagonal pivot selection */
            int piv_idx = -1;
            int best_deg = n + 1;
            size_t best_bits = (size_t)-1;
            for (int i = k; i < n; ++i) {
                if (mpz_sgn(A[(size_t)i * n + i]) <= 0) continue;
                int deg = 0;
                const mpz_t *ri = A + (size_t)i * n;
                for (int j = k; j < n; ++j) {
                    if (j != i && mpz_sgn(ri[j]) != 0) ++deg;
                }
                size_t bits = mpz_sizeinbase(ri[i], 2);
                if (piv_idx == -1 || deg < best_deg ||
                    (deg == best_deg && bits < best_bits) ||
                    (deg == best_deg && bits == best_bits &&
                     mpz_cmp(ri[i], A[(size_t)piv_idx * n + piv_idx]) > 0)) {
                    piv_idx = i;
                    best_deg = deg;
                    best_bits = bits;
                }
            }

            if (piv_idx == -1) {
                /* All remaining diagonals are zero: check for nonzero off-diagonals */
                for (int i = k; i < n && is_psd; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        int s = mpz_sgn(A[(size_t)i * n + j]);
                        if (s != 0) {
                            is_psd = 0;
                            fail_reason = FX_SDP_FAIL_OFFDIAG_ZERO_DIAG;
                            fail_i = i;
                            fail_j = j;
                            fail_sign = s;
                            rank = k;
                            break;
                        }
                    }
                }
                break;
            }

            if (piv_idx != k) {
                swap_active_sym_mpz(n, A, perm, k, piv_idx);
            }

            mpz_set(pivs[k], A[(size_t)k * n + k]);
            rank = k + 1;

            /* Fraction-free symmetric Schur complement update on [k+1..n-1] */
            const mpz_t *row_k = A + (size_t)k * n;
            for (int i = k + 1; i < n; ++i) {
                mpz_t *row_i = A + (size_t)i * n;
                const int aik_nz = (mpz_sgn(row_i[k]) != 0);
                for (int j = i; j < n; ++j) {
                    const int akj_nz = (mpz_sgn(row_k[j]) != 0);
                    if (!aik_nz || !akj_nz) {
                        if (mpz_sgn(row_i[j]) != 0) {
                            if (k > 0) {
                                mpz_mul(t1, pivs[k], row_i[j]);
                                mpz_divexact(row_i[j], t1, pivs[k - 1]);
                            } else {
                                mpz_mul(row_i[j], pivs[k], row_i[j]);
                            }
                            if (j != i) mpz_set(A[(size_t)j * n + i], row_i[j]);
                        }
                    } else {
                        mpz_mul(t1, pivs[k], row_i[j]);
                        mpz_submul(t1, row_i[k], row_k[j]);
                        if (k > 0) {
                            mpz_divexact(row_i[j], t1, pivs[k - 1]);
                        } else {
                            mpz_set(row_i[j], t1);
                        }
                        if (j != i) mpz_set(A[(size_t)j * n + i], row_i[j]);
                    }
                }
            }
        }

        const double t_exp0 = fx_now_ms();
        if (stats) stats->factor_ms = t_exp0 - t_fac0;

        if (!is_psd) {
            /* Construct exact rational pullback witness v^T X v < 0 */
            mpq_t *z = fx_mpq_alloc((size_t)n);
            mpq_t *v = fx_mpq_alloc((size_t)n);
            mpq_t tmp_q, prod_q, sum_q, vXv_q;
            mpq_init(tmp_q);
            mpq_init(prod_q);
            mpq_init(sum_q);
            mpq_init(vXv_q);
            if (!z || !v) {
                rc = FX_ERR_ALLOC;
            } else {
                mpq_set_si(z[fail_i], 1, 1);
                if (fail_reason == FX_SDP_FAIL_OFFDIAG_ZERO_DIAG) {
                    mpq_set_si(z[fail_j], (fail_sign > 0) ? -1 : 1, 1);
                }
                for (int r = rank - 1; r >= 0; --r) {
                    mpq_set_ui(sum_q, 0, 1);
                    for (int j = r + 1; j < n; ++j) {
                        if (mpq_sgn(z[j]) != 0 && mpz_sgn(A[(size_t)j * n + r]) != 0) {
                            mpz_set(mpq_numref(tmp_q), A[(size_t)j * n + r]);
                            mpz_set(mpq_denref(tmp_q), pivs[r]);
                            mpq_canonicalize(tmp_q);
                            mpq_mul(prod_q, tmp_q, z[j]);
                            mpq_add(sum_q, sum_q, prod_q);
                        }
                    }
                    mpq_sub(z[r], z[r], sum_q);
                }
                for (int r = 0; r < n; ++r) {
                    mpq_set(v[perm[r]], z[r]);
                }
                eval_quad_form_mpq(n, X, v, vXv_q);
                if (mpq_sgn(vXv_q) >= 0) {
                    rc = FX_ERR_NO_CONVERGE;
                } else {
                    if (witness_v_str_out) {
                        for (int r = 0; r < n; ++r) {
                            witness_v_str_out[r] = fx_mpq_to_new_str(v[r]);
                        }
                    }
                    if (vXv_str_out) {
                        *vXv_str_out = fx_mpq_to_new_str(vXv_q);
                    }
                }
            }
            mpq_clear(tmp_q);
            mpq_clear(prod_q);
            mpq_clear(sum_q);
            mpq_clear(vXv_q);
            fx_mpq_free(z, (size_t)n);
            fx_mpq_free(v, (size_t)n);
        } else {
            /* Compute exact canonical pivots D[0..n-1] and optional strict-lower L */
            mpq_t qtmp;
            mpq_init(qtmp);
            if (export_factors && perm_out) {
                for (int i = 0; i < n; ++i) perm_out[i] = perm[i];
            }
            for (int t = 0; t < n; ++t) {
                if (t < rank) {
                    mpz_set(mpq_numref(qtmp), pivs[t]);
                    if (t == 0) {
                        mpz_set(mpq_denref(qtmp), G);
                    } else {
                        mpz_mul(mpq_denref(qtmp), G, pivs[t - 1]);
                    }
                    mpq_canonicalize(qtmp);
                    int bn = (int)mpz_sizeinbase(mpq_numref(qtmp), 2);
                    int bd = (int)mpz_sizeinbase(mpq_denref(qtmp), 2);
                    int bmax = (bn > bd) ? bn : bd;
                    if (bmax > max_piv_bits) max_piv_bits = bmax;
                    if (export_factors && D_str_out) {
                        D_str_out[t] = fx_mpq_to_new_str(qtmp);
                    }
                } else {
                    if (export_factors && D_str_out) {
                        mpq_set_ui(qtmp, 0, 1);
                        D_str_out[t] = fx_mpq_to_new_str(qtmp);
                    }
                }
            }
            if (export_factors && L_lower_str_out) {
                size_t lidx = 0;
                for (int i = 1; i < n; ++i) {
                    const mpz_t *row_i = A + (size_t)i * n;
                    for (int j = 0; j < i; ++j) {
                        if (j < rank && mpz_sgn(row_i[j]) != 0) {
                            mpz_set(mpq_numref(qtmp), row_i[j]);
                            mpz_set(mpq_denref(qtmp), pivs[j]);
                            mpq_canonicalize(qtmp);
                            L_lower_str_out[lidx++] = fx_mpq_to_new_str(qtmp);
                        } else {
                            mpq_set_ui(qtmp, 0, 1);
                            L_lower_str_out[lidx++] = fx_mpq_to_new_str(qtmp);
                        }
                    }
                }
            }
            mpq_clear(qtmp);
        }

        if (stats) stats->export_ms = fx_now_ms() - t_exp0;
        mpz_clear(t1);
        mpz_clear(scale);
        fx_mpz_free(A, nn);
        fx_mpz_free(pivs, (size_t)n);
    } else {
        /* --------------------------------------------------------------------
         * Fallback Path: Direct GMP mpq_t Pivoted LDL^T (for ultra-wide LCMs)
         * ------------------------------------------------------------------ */
        mpq_t *W = fx_mpq_alloc(nn);
        mpq_t *L = fx_mpq_alloc(nn);
        mpq_t *D = fx_mpq_alloc((size_t)n);
        if (!W || !L || !D) {
            fx_mpq_free(W, nn);
            fx_mpq_free(L, nn);
            fx_mpq_free(D, (size_t)n);
            mpz_clear(G);
            fx_mpq_free(X, nn);
            free(perm);
            if (stats) stats->status = FX_ERR_ALLOC;
            return FX_ERR_ALLOC;
        }
        for (size_t t = 0; t < nn; ++t) mpq_set(W[t], X[t]);
        for (int i = 0; i < n; ++i) mpq_set_ui(L[(size_t)i * n + i], 1, 1);

        mpq_t prod;
        mpq_init(prod);

        for (int k = 0; k < n; ++k) {
            for (int i = k; i < n; ++i) {
                if (mpq_sgn(W[(size_t)i * n + i]) < 0) {
                    is_psd = 0;
                    fail_reason = FX_SDP_FAIL_NEG_DIAG;
                    fail_i = i;
                    rank = k;
                    break;
                }
            }
            if (!is_psd) break;

            int piv_idx = -1;
            int best_deg = n + 1;
            size_t best_bits = (size_t)-1;
            for (int i = k; i < n; ++i) {
                if (mpq_sgn(W[(size_t)i * n + i]) <= 0) continue;
                int deg = 0;
                const mpq_t *ri = W + (size_t)i * n;
                for (int j = k; j < n; ++j) {
                    if (j != i && mpq_sgn(ri[j]) != 0) ++deg;
                }
                size_t bits = mpz_sizeinbase(mpq_numref(ri[i]), 2) +
                              mpz_sizeinbase(mpq_denref(ri[i]), 2);
                if (piv_idx == -1 || deg < best_deg ||
                    (deg == best_deg && bits < best_bits)) {
                    piv_idx = i;
                    best_deg = deg;
                    best_bits = bits;
                }
            }

            if (piv_idx == -1) {
                for (int i = k; i < n && is_psd; ++i) {
                    for (int j = i + 1; j < n; ++j) {
                        int s = mpq_sgn(W[(size_t)i * n + j]);
                        if (s != 0) {
                            is_psd = 0;
                            fail_reason = FX_SDP_FAIL_OFFDIAG_ZERO_DIAG;
                            fail_i = i;
                            fail_j = j;
                            fail_sign = s;
                            rank = k;
                            break;
                        }
                    }
                }
                break;
            }

            if (piv_idx != k) {
                swap_active_sym_mpq(n, W, L, perm, k, piv_idx);
            }

            mpq_set(D[k], W[(size_t)k * n + k]);
            rank = k + 1;

            for (int i = k + 1; i < n; ++i) {
                if (mpq_sgn(W[(size_t)i * n + k]) != 0) {
                    mpq_div(L[(size_t)i * n + k], W[(size_t)i * n + k], D[k]);
                } else {
                    mpq_set_ui(L[(size_t)i * n + k], 0, 1);
                }
            }
            for (int i = k + 1; i < n; ++i) {
                if (mpq_sgn(L[(size_t)i * n + k]) == 0) continue;
                for (int j = i; j < n; ++j) {
                    if (mpq_sgn(W[(size_t)k * n + j]) == 0) continue;
                    mpq_mul(prod, L[(size_t)i * n + k], W[(size_t)k * n + j]);
                    mpq_sub(W[(size_t)i * n + j], W[(size_t)i * n + j], prod);
                    if (j != i) mpq_set(W[(size_t)j * n + i], W[(size_t)i * n + j]);
                }
            }
        }

        const double t_exp0 = fx_now_ms();
        if (stats) stats->factor_ms = t_exp0 - t_fac0;

        if (!is_psd) {
            mpq_t *z = fx_mpq_alloc((size_t)n);
            mpq_t *v = fx_mpq_alloc((size_t)n);
            mpq_t vXv_q;
            mpq_init(vXv_q);
            if (!z || !v) {
                rc = FX_ERR_ALLOC;
            } else {
                mpq_set_si(z[fail_i], 1, 1);
                if (fail_reason == FX_SDP_FAIL_OFFDIAG_ZERO_DIAG) {
                    mpq_set_si(z[fail_j], (fail_sign > 0) ? -1 : 1, 1);
                }
                for (int r = rank - 1; r >= 0; --r) {
                    for (int j = r + 1; j < n; ++j) {
                        if (mpq_sgn(z[j]) != 0 && mpq_sgn(L[(size_t)j * n + r]) != 0) {
                            mpq_mul(prod, L[(size_t)j * n + r], z[j]);
                            mpq_sub(z[r], z[r], prod);
                        }
                    }
                }
                for (int r = 0; r < n; ++r) mpq_set(v[perm[r]], z[r]);
                eval_quad_form_mpq(n, X, v, vXv_q);
                if (mpq_sgn(vXv_q) >= 0) {
                    rc = FX_ERR_NO_CONVERGE;
                } else {
                    if (witness_v_str_out) {
                        for (int r = 0; r < n; ++r) witness_v_str_out[r] = fx_mpq_to_new_str(v[r]);
                    }
                    if (vXv_str_out) *vXv_str_out = fx_mpq_to_new_str(vXv_q);
                }
            }
            mpq_clear(vXv_q);
            fx_mpq_free(z, (size_t)n);
            fx_mpq_free(v, (size_t)n);
        } else {
            if (export_factors && perm_out) {
                for (int i = 0; i < n; ++i) perm_out[i] = perm[i];
            }
            for (int t = 0; t < n; ++t) {
                if (t < rank) {
                    int bn = (int)mpz_sizeinbase(mpq_numref(D[t]), 2);
                    int bd = (int)mpz_sizeinbase(mpq_denref(D[t]), 2);
                    int bmax = (bn > bd) ? bn : bd;
                    if (bmax > max_piv_bits) max_piv_bits = bmax;
                }
                if (export_factors && D_str_out) {
                    D_str_out[t] = fx_mpq_to_new_str(D[t]);
                }
            }
            if (export_factors && L_lower_str_out) {
                size_t lidx = 0;
                for (int i = 1; i < n; ++i) {
                    for (int j = 0; j < i; ++j) {
                        L_lower_str_out[lidx++] = fx_mpq_to_new_str(L[(size_t)i * n + j]);
                    }
                }
            }
        }

        if (stats) stats->export_ms = fx_now_ms() - t_exp0;
        mpq_clear(prod);
        fx_mpq_free(W, nn);
        fx_mpq_free(L, nn);
        fx_mpq_free(D, (size_t)n);
    }

    mpz_clear(G);
    fx_mpq_free(X, nn);
    free(perm);

    if (stats) {
        stats->status = rc;
        stats->is_psd = (rc == FX_OK) ? is_psd : 0;
        stats->is_pd = (rc == FX_OK && is_psd && rank == n) ? 1 : 0;
        stats->rank = rank;
        stats->used_bareiss = use_bareiss;
        stats->fail_reason = fail_reason;
        stats->max_pivot_bits = max_piv_bits;
        stats->elapsed_ms = fx_now_ms() - t0;
    }
    return rc;
}

/* ============================================================================
 * ENGINE 6B: Batch Exact Rational Polytope / Simplex PSD-Exclusion Verifier
 *   Certifies conv(U_k [S_lo^(k), S_hi^(k)]) cap S_+^d == empty via exact Q
 *   max_{k < V} sup_{S in [S_lo^(k), S_hi^(k)]} <W, S> < 0.
 * ========================================================================== */

FX_API int fx_sdp_certify_polytope_excl_str(
    int d,
    int n_polytopes,
    int verts_per_poly,
    int witness_is_rank1,
    const char *const *W_str,
    const char *const *S_lo_upper_str,
    const char *const *S_hi_upper_str,
    uint8_t *passed_out,
    char **max_hi_str_out,
    fx_sdp_polytope_stats_t *stats)
{
    const double t0 = fx_now_ms();
    if (stats) {
        memset(stats, 0, sizeof(*stats));
    }
    if (d <= 0 || n_polytopes <= 0 || verts_per_poly <= 0 ||
        !W_str || !S_lo_upper_str || !S_hi_upper_str || !passed_out) {
        if (stats) stats->status = FX_ERR_INVALID_ARG;
        return FX_ERR_INVALID_ARG;
    }

    const size_t U = (size_t)d * (size_t)(d + 1) / 2;
    mpq_t *W_mat = fx_mpq_alloc(U);
    mpq_t *w_vec = witness_is_rank1 ? fx_mpq_alloc((size_t)d) : NULL;
    if (!W_mat || (witness_is_rank1 && !w_vec)) {
        fx_mpq_free(W_mat, U);
        fx_mpq_free(w_vec, (size_t)d);
        if (stats) stats->status = FX_ERR_ALLOC;
        return FX_ERR_ALLOC;
    }

    mpq_t lo_q, hi_q, term_q, acc_q, max_hi_q;
    mpq_init(lo_q);
    mpq_init(hi_q);
    mpq_init(term_q);
    mpq_init(acc_q);
    mpq_init(max_hi_q);

    int rc = FX_OK;
    int n_cert = 0;

    for (int b = 0; b < n_polytopes && rc == FX_OK; ++b) {
        if (witness_is_rank1) {
            const size_t woff = (size_t)b * (size_t)d;
            for (int i = 0; i < d; ++i) {
                if (fx_mpq_set_from_str(w_vec[i], W_str[woff + (size_t)i]) != FX_OK) {
                    rc = FX_ERR_INVALID_ARG;
                    break;
                }
            }
            if (rc != FX_OK) break;
            size_t u = 0;
            for (int i = 0; i < d; ++i) {
                for (int j = i; j < d; ++j) {
                    mpq_mul(W_mat[u++], w_vec[i], w_vec[j]);
                }
            }
        } else {
            const size_t woff = (size_t)b * U;
            for (size_t u = 0; u < U; ++u) {
                if (fx_mpq_set_from_str(W_mat[u], W_str[woff + u]) != FX_OK) {
                    rc = FX_ERR_INVALID_ARG;
                    break;
                }
            }
            if (rc != FX_OK) break;
        }

        for (int v = 0; v < verts_per_poly && rc == FX_OK; ++v) {
            const size_t base = ((size_t)b * (size_t)verts_per_poly + (size_t)v) * U;
            mpq_set_ui(acc_q, 0, 1);
            size_t u = 0;
            for (int i = 0; i < d && rc == FX_OK; ++i) {
                for (int j = i; j < d; ++j) {
                    if (fx_mpq_set_from_str(lo_q, S_lo_upper_str[base + u]) != FX_OK ||
                        fx_mpq_set_from_str(hi_q, S_hi_upper_str[base + u]) != FX_OK ||
                        mpq_cmp(lo_q, hi_q) > 0) {
                        rc = FX_ERR_INVALID_ARG;
                        break;
                    }
                    const int sg = mpq_sgn(W_mat[u]);
                    if (sg != 0) {
                        mpq_mul(term_q, W_mat[u], (sg > 0) ? hi_q : lo_q);
                        if (j != i) mpq_add(term_q, term_q, term_q);
                        mpq_add(acc_q, acc_q, term_q);
                    }
                    ++u;
                }
            }
            if (rc != FX_OK) break;
            if (v == 0 || mpq_cmp(acc_q, max_hi_q) > 0) {
                mpq_set(max_hi_q, acc_q);
            }
        }
        if (rc != FX_OK) break;

        if (mpq_sgn(max_hi_q) < 0) {
            passed_out[b] = 1;
            ++n_cert;
        } else {
            passed_out[b] = 0;
        }
        if (max_hi_str_out) {
            max_hi_str_out[b] = fx_mpq_to_new_str(max_hi_q);
        }
    }

    if (rc != FX_OK && max_hi_str_out) {
        /* Free any strings allocated before error */
        for (int b = 0; b < n_polytopes; ++b) {
            if (max_hi_str_out[b]) {
                free(max_hi_str_out[b]);
                max_hi_str_out[b] = NULL;
            }
        }
    }

    mpq_clear(lo_q);
    mpq_clear(hi_q);
    mpq_clear(term_q);
    mpq_clear(acc_q);
    mpq_clear(max_hi_q);
    fx_mpq_free(W_mat, U);
    fx_mpq_free(w_vec, (size_t)d);

    if (stats) {
        stats->status = rc;
        stats->n_polytopes = n_polytopes;
        stats->n_certified = (rc == FX_OK) ? n_cert : 0;
        stats->elapsed_ms = fx_now_ms() - t0;
    }
    return rc;
}
