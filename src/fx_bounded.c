#define FACETEX_BUILD_DLL
#include "facetex.h"
#include "fx_sparse_internal.h"

#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <float.h>

/* ============================================================================
 * FacetEx v2.0 — Native Bounded-Variable Sparse Exact LP Engine
 *   min c^T x   s.t.   A x = b,   l <= x <= u
 *
 * Features:
 *   1. Native finite/infinite lower & upper bounds (ZERO bound-slack row bloat!)
 *   2. Devex approximate steepest-edge pricing (Harris 1973) + Bound-Flipping
 *      + Two-Pass Harris Ratio Test + Incremental FTRAN/BTRAN updates
 *   3. Exact 61-bit M61 Sparse Markowitz Dixon Certification for ALL 3 outcomes:
 *      - FX_OK             (0) : Exact KKT Primal-Dual Optimal Witness (x, y, s, obj)
 *      - FX_ERR_INFEASIBLE (-4): Exact Farkas Dual Infeasibility Ray y in Q^m
 *      - FX_ERR_UNBOUNDED  (-5): Exact Feasible Point x0 & Recession Ray r in Q^n
 * ========================================================================== */

static void build_basis_csc_mpq(int m, const int *A_cptr, const int *A_ridx, const mpq_t *A_val,
                                const int *B_idx, int **AB_cptr_out, int **AB_ridx_out,
                                mpq_t **AB_val_out, int *nnz_out) {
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
    *AB_cptr_out = AB_cptr;
    *AB_ridx_out = AB_ridx;
    *AB_val_out  = AB_val;
    *nnz_out     = nnz_B;
}

/* Compute exact b_eff = b - sum_{j not in B} A[:,j] * x_nb[j] and set nonbasic x_out[j]. */
static void compute_bounded_rhs_mpq(int m, int n,
                                    const int *A_cptr, const int *A_ridx, const mpq_t *A_val,
                                    const mpq_t *b, const mpq_t *lb, const mpq_t *ub,
                                    const int *vstat, mpq_t *x_out, mpq_t *b_eff) {
    for (int i = 0; i < m; ++i) mpq_set(b_eff[i], b[i]);
    mpq_t prod;
    mpq_init(prod);
    for (int j = 0; j < n; ++j) {
        int st = vstat[j];
        if (st == FX_VSTAT_BASIC) {
            mpq_set_ui(x_out[j], 0, 1);
            continue;
        }
        if (st == FX_VSTAT_AT_LO || st == FX_VSTAT_FIXED) {
            mpq_set(x_out[j], lb[j]);
        } else if (st == FX_VSTAT_AT_UP) {
            mpq_set(x_out[j], ub[j]);
        } else {
            mpq_set_ui(x_out[j], 0, 1);
        }
        if (mpq_sgn(x_out[j]) != 0) {
            for (int t = A_cptr[j]; t < A_cptr[j + 1]; ++t) {
                mpq_mul(prod, A_val[t], x_out[j]);
                mpq_sub(b_eff[A_ridx[t]], b_eff[A_ridx[t]], prod);
            }
        }
    }
    mpq_clear(prod);
}

/* Exact bounded KKT evaluator via ONE 61-bit Sparse Markowitz Dixon pair solve! */
static int fx_bounded_eval_basis_mpq(int m, int n,
                                     const int *A_cptr, const int *A_ridx, const mpq_t *A_val,
                                     const mpq_t *b, const mpq_t *c,
                                     const mpq_t *lb, const mpq_t *ub,
                                     const uint8_t *has_lb, const uint8_t *has_ub,
                                     const int *B_idx, const int *vstat,
                                     mpq_t *x_out, mpq_t *y_out, mpq_t *s_out,
                                     int *primal_ok, int *dual_ok) {
    *primal_ok = 0;
    *dual_ok = 0;
    int *AB_cptr = NULL, *AB_ridx = NULL, nnz_B = 0;
    mpq_t *AB_val = NULL;
    build_basis_csc_mpq(m, A_cptr, A_ridx, A_val, B_idx, &AB_cptr, &AB_ridx, &AB_val, &nnz_B);

    mpq_t *b_eff = fx_mpq_alloc((size_t)m);
    mpq_t *cB    = fx_mpq_alloc((size_t)m);
    mpq_t *xB    = fx_mpq_alloc((size_t)m);
    compute_bounded_rhs_mpq(m, n, A_cptr, A_ridx, A_val, b, lb, ub, vstat, x_out, b_eff);
    for (int k = 0; k < m; ++k) mpq_set(cB[k], c[B_idx[k]]);

    int rc = fx_mpq_solve_dixon_sparse_pair(m, AB_cptr, AB_ridx, AB_val, b_eff, cB, xB, y_out);
    if (rc == FX_OK) {
        int pok = 1;
        for (int k = 0; k < m; ++k) {
            int j = B_idx[k];
            mpq_set(x_out[j], xB[k]);
            if (has_lb[j] && mpq_cmp(xB[k], lb[j]) < 0) pok = 0;
            if (has_ub[j] && mpq_cmp(xB[k], ub[j]) > 0) pok = 0;
        }
        int dok = 1;
        mpq_t dot, prod;
        mpq_init(dot); mpq_init(prod);
        for (int j = 0; j < n; ++j) {
            int st = vstat[j];
            if (st == FX_VSTAT_BASIC) {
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
                int sg = mpq_sgn(s_out[j]);
                if (st == FX_VSTAT_AT_LO && sg < 0) dok = 0;
                else if (st == FX_VSTAT_AT_UP && sg > 0) dok = 0;
                else if (st == FX_VSTAT_FREE && sg != 0) dok = 0;
            }
        }
        mpq_clear(dot); mpq_clear(prod);
        *primal_ok = pok;
        *dual_ok = dok;
    }

    free(AB_cptr); free(AB_ridx);
    fx_mpq_free(AB_val, (size_t)(nnz_B > 0 ? nnz_B : 1));
    fx_mpq_free(b_eff, (size_t)m);
    fx_mpq_free(cB, (size_t)m);
    fx_mpq_free(xB, (size_t)m);
    return rc;
}

/* Exact GMP Farkas Infeasibility Certificate Verification:
 * Finds y in Q^m solving A_B^T y = c_P1_B and verifies independently:
 *   1. For every j: (A^T y)_j > 0 => u_j < +inf,  (A^T y)_j < 0 => l_j > -inf
 *   2. b^T y > sum_{(A^T y)_j > 0} (A^T y)_j u_j + sum_{(A^T y)_j < 0} (A^T y)_j l_j */
static int fx_bounded_certify_farkas_mpq(int m, int n,
                                         const int *A_cptr, const int *A_ridx, const mpq_t *A_val,
                                         const mpq_t *b, const mpq_t *lb, const mpq_t *ub,
                                         const uint8_t *has_lb, const uint8_t *has_ub,
                                         const int *B_idx, const int *vstat,
                                         mpq_t *y_fark_out) {
    int *AB_cptr = NULL, *AB_ridx = NULL, nnz_B = 0;
    mpq_t *AB_val = NULL;
    build_basis_csc_mpq(m, A_cptr, A_ridx, A_val, B_idx, &AB_cptr, &AB_ridx, &AB_val, &nnz_B);

    mpq_t *b_eff = fx_mpq_alloc((size_t)m);
    mpq_t *x_tmp = fx_mpq_alloc((size_t)n);
    mpq_t *xB    = fx_mpq_alloc((size_t)m);
    mpq_t *cP1   = fx_mpq_alloc((size_t)m);
    compute_bounded_rhs_mpq(m, n, A_cptr, A_ridx, A_val, b, lb, ub, vstat, x_tmp, b_eff);

    /* Step 1: exact xB to identify exact violated bounds for Phase-I dual cost */
    int rc = fx_mpq_solve_dixon_sparse_pair(m, AB_cptr, AB_ridx, AB_val, b_eff, NULL, xB, NULL);
    int certified = 0;
    if (rc == FX_OK) {
        int any_viol = 0;
        for (int k = 0; k < m; ++k) {
            int j = B_idx[k];
            if (has_lb[j] && mpq_cmp(xB[k], lb[j]) < 0) {
                mpq_set_si(cP1[k], -1, 1);
                any_viol = 1;
            } else if (has_ub[j] && mpq_cmp(xB[k], ub[j]) > 0) {
                mpq_set_si(cP1[k], 1, 1);
                any_viol = 1;
            } else {
                mpq_set_ui(cP1[k], 0, 1);
            }
        }
        if (any_viol) {
            rc = fx_mpq_solve_dixon_sparse_pair(m, AB_cptr, AB_ridx, AB_val, NULL, cP1, NULL, y_fark_out);
            if (rc == FX_OK) {
                mpq_t by, bnd_sum, dot, prod;
                mpq_init(by); mpq_init(bnd_sum); mpq_init(dot); mpq_init(prod);
                mpq_set_ui(by, 0, 1);
                mpq_set_ui(bnd_sum, 0, 1);
                for (int i = 0; i < m; ++i) {
                    if (mpq_sgn(b[i]) != 0 && mpq_sgn(y_fark_out[i]) != 0) {
                        mpq_mul(prod, b[i], y_fark_out[i]);
                        mpq_add(by, by, prod);
                    }
                }
                int ok = 1;
                for (int j = 0; j < n; ++j) {
                    mpq_set_ui(dot, 0, 1);
                    for (int t = A_cptr[j]; t < A_cptr[j + 1]; ++t) {
                        int i = A_ridx[t];
                        if (mpq_sgn(y_fark_out[i]) != 0) {
                            mpq_mul(prod, A_val[t], y_fark_out[i]);
                            mpq_add(dot, dot, prod);
                        }
                    }
                    int sg = mpq_sgn(dot);
                    if (sg > 0) {
                        if (!has_ub[j]) { ok = 0; break; }
                        mpq_mul(prod, dot, ub[j]);
                        mpq_add(bnd_sum, bnd_sum, prod);
                    } else if (sg < 0) {
                        if (!has_lb[j]) { ok = 0; break; }
                        mpq_mul(prod, dot, lb[j]);
                        mpq_add(bnd_sum, bnd_sum, prod);
                    }
                }
                if (ok && mpq_cmp(by, bnd_sum) > 0) certified = 1;
                mpq_clear(by); mpq_clear(bnd_sum); mpq_clear(dot); mpq_clear(prod);
            }
        }
    }

    free(AB_cptr); free(AB_ridx);
    fx_mpq_free(AB_val, (size_t)(nnz_B > 0 ? nnz_B : 1));
    fx_mpq_free(b_eff, (size_t)m);
    fx_mpq_free(x_tmp, (size_t)n);
    fx_mpq_free(xB, (size_t)m);
    fx_mpq_free(cP1, (size_t)m);
    return certified ? FX_OK : FX_ERR_NO_CONVERGE;
}

/* Exact GMP Primal Unboundedness Certificate Verification:
 * Verifies x0 feasible (A x0 = b, l <= x0 <= u) AND ray r satisfying:
 *   A r = 0, (r_j < 0 => l_j = -inf), (r_j > 0 => u_j = +inf), and c^T r < 0! */
static int fx_bounded_certify_unbounded_mpq(int m, int n,
                                            const int *A_cptr, const int *A_ridx, const mpq_t *A_val,
                                            const mpq_t *b, const mpq_t *c,
                                            const mpq_t *lb, const mpq_t *ub,
                                            const uint8_t *has_lb, const uint8_t *has_ub,
                                            const int *B_idx, const int *vstat,
                                            int e_col, int dir,
                                            mpq_t *x0_out, mpq_t *ray_out) {
    if (e_col < 0 || e_col >= n || (dir != 1 && dir != -1)) return FX_ERR_INVALID_ARG;
    int *AB_cptr = NULL, *AB_ridx = NULL, nnz_B = 0;
    mpq_t *AB_val = NULL;
    build_basis_csc_mpq(m, A_cptr, A_ridx, A_val, B_idx, &AB_cptr, &AB_ridx, &AB_val, &nnz_B);

    mpq_t *b_eff   = fx_mpq_alloc((size_t)m);
    mpq_t *xB      = fx_mpq_alloc((size_t)m);
    mpq_t *rhs_ray = fx_mpq_alloc((size_t)m);
    mpq_t *rB      = fx_mpq_alloc((size_t)m);

    compute_bounded_rhs_mpq(m, n, A_cptr, A_ridx, A_val, b, lb, ub, vstat, x0_out, b_eff);
    for (int i = 0; i < m; ++i) mpq_set_ui(rhs_ray[i], 0, 1);
    for (int t = A_cptr[e_col]; t < A_cptr[e_col + 1]; ++t) {
        if (dir > 0) mpq_neg(rhs_ray[A_ridx[t]], A_val[t]);
        else         mpq_set(rhs_ray[A_ridx[t]], A_val[t]);
    }

    int rc1 = fx_mpq_solve_dixon_sparse_pair(m, AB_cptr, AB_ridx, AB_val, b_eff, NULL, xB, NULL);
    int rc2 = (rc1 == FX_OK)
        ? fx_mpq_solve_dixon_sparse_pair(m, AB_cptr, AB_ridx, AB_val, rhs_ray, NULL, rB, NULL)
        : rc1;

    int certified = 0;
    if (rc1 == FX_OK && rc2 == FX_OK) {
        int ok = 1;
        for (int j = 0; j < n; ++j) mpq_set_ui(ray_out[j], 0, 1);
        mpq_set_si(ray_out[e_col], dir, 1);
        for (int k = 0; k < m; ++k) {
            int j = B_idx[k];
            mpq_set(x0_out[j], xB[k]);
            mpq_set(ray_out[j], rB[k]);
            if (has_lb[j] && mpq_cmp(xB[k], lb[j]) < 0) ok = 0;
            if (has_ub[j] && mpq_cmp(xB[k], ub[j]) > 0) ok = 0;
        }
        for (int j = 0; j < n && ok; ++j) {
            int sg = mpq_sgn(ray_out[j]);
            if (sg < 0 && has_lb[j]) ok = 0;
            if (sg > 0 && has_ub[j]) ok = 0;
        }
        if (ok) {
            mpq_t cr, prod;
            mpq_init(cr); mpq_init(prod);
            mpq_set_ui(cr, 0, 1);
            for (int j = 0; j < n; ++j) {
                if (mpq_sgn(c[j]) != 0 && mpq_sgn(ray_out[j]) != 0) {
                    mpq_mul(prod, c[j], ray_out[j]);
                    mpq_add(cr, cr, prod);
                }
            }
            if (mpq_sgn(cr) < 0) certified = 1;
            mpq_clear(cr); mpq_clear(prod);
        }
    }

    free(AB_cptr); free(AB_ridx);
    fx_mpq_free(AB_val, (size_t)(nnz_B > 0 ? nnz_B : 1));
    fx_mpq_free(b_eff, (size_t)m);
    fx_mpq_free(xB, (size_t)m);
    fx_mpq_free(rhs_ray, (size_t)m);
    fx_mpq_free(rB, (size_t)m);
    return certified ? FX_OK : FX_ERR_NO_CONVERGE;
}

/* ============================================================================
 * Fast Native Bounded Revised Simplex in Float64:
 *   - Devex Approximate Steepest-Edge Pricing (Harris 1973)
 *   - Bound-Flipping (0 basis updates when entering var hits opposite bound!)
 *   - Two-Pass Harris Ratio Test (degenerate Netlib stability!)
 *   - Incremental xB / sN updates with 32-pivot eta-file + periodic refactorization
 * ========================================================================== */
static int fx_bounded_simplex_f64(int m, int n,
                                  const int *cptr, const int *crow, const double *cval,
                                  const double *b, const double *c,
                                  const double *lb, const double *ub,
                                  const uint8_t *has_lb, const uint8_t *has_ub,
                                  int *B_idx, int *vstat,
                                  int max_pivots, double time_limit_ms,
                                  int *unb_e_out, int *unb_dir_out, int *pivs_out) {
    enum { MAX_ETA = 32 };
    *unb_e_out = -1;
    *unb_dir_out = 0;
    *pivs_out = 0;

    fx_slu_f64_t lu;
    memset(&lu, 0, sizeof(lu));
    fx_eta_f64_t etas[MAX_ETA];
    memset(etas, 0, sizeof(etas));
    int n_eta = 0;

    double *xB    = (double *)malloc((size_t)m * sizeof(double));
    double *b_eff = (double *)malloc((size_t)m * sizeof(double));
    double *cB    = (double *)malloc((size_t)m * sizeof(double));
    double *y     = (double *)malloc((size_t)m * sizeof(double));
    double *sN    = (double *)malloc((size_t)n * sizeof(double));
    double *w_dev = (double *)malloc((size_t)n * sizeof(double));
    uint8_t *ref  = (uint8_t *)malloc((size_t)n * sizeof(uint8_t));
    double *rhs   = (double *)malloc((size_t)m * sizeof(double));
    double *d_col = (double *)malloc((size_t)m * sizeof(double));
    double *u_row = (double *)malloc((size_t)m * sizeof(double));
    double *w     = (double *)malloc((size_t)m * sizeof(double));
    double *tmp   = (double *)malloc((size_t)m * sizeof(double));

    for (int j = 0; j < n; ++j) {
        w_dev[j] = 1.0;
        ref[j] = (vstat[j] != FX_VSTAT_BASIC) ? 1 : 0;
    }

    const double P_TOL = 1e-7, D_TOL = 1e-7, PIV_TOL = 1e-9;
    int need_fac = 1;
    int need_recomp = 1;
    int phase = 1; /* 1 = Feasibility (SOI), 2 = Optimality */
    int result = FX_ERR_NO_CONVERGE;
    int devex_age = 0;
    int stall_cnt = 0;
    double prev_metric = 1e300;
    double t_start = fx_now_ms();

    for (int step = 0; step < max_pivots; ++step) {
        if ((step & 63) == 63 && (fx_now_ms() - t_start) > time_limit_ms) break;

        if (need_fac || n_eta >= MAX_ETA) {
            for (int e = 0; e < n_eta; ++e) { free(etas[e].idx); free(etas[e].val); }
            n_eta = 0;
            fx_slu_f64_free(&lu);
            if (fx_slu_f64_factor_basis(m, cptr, crow, cval, B_idx, &lu) != FX_OK) break;
            need_fac = 0;
            need_recomp = 1;
        }

        if (need_recomp) {
            memcpy(b_eff, b, (size_t)m * sizeof(double));
            for (int j = 0; j < n; ++j) {
                int st = vstat[j];
                if (st == FX_VSTAT_BASIC || st == FX_VSTAT_FREE) continue;
                double xj = (st == FX_VSTAT_AT_UP) ? ub[j] : lb[j];
                if (xj != 0.0) {
                    for (int t = cptr[j]; t < cptr[j + 1]; ++t) b_eff[crow[t]] -= cval[t] * xj;
                }
            }
            fx_eta_ftran(&lu, etas, n_eta, b_eff, xB, w);
        }

        /* Compute Phase-I sum of infeasibilities */
        double sum_inf = 0.0;
        for (int k = 0; k < m; ++k) {
            int j = B_idx[k];
            if (has_lb[j] && xB[k] < lb[j] - P_TOL) sum_inf += (lb[j] - xB[k]);
            else if (has_ub[j] && xB[k] > ub[j] + P_TOL) sum_inf += (xB[k] - ub[j]);
        }

        int new_phase = (sum_inf > P_TOL) ? 1 : 2;
        if (new_phase != phase) {
            phase = new_phase;
            need_recomp = 1;
            stall_cnt = 0;
            prev_metric = 1e300;
        }

        if (need_recomp || phase == 1) {
            if (phase == 1) {
                for (int k = 0; k < m; ++k) {
                    int j = B_idx[k];
                    if (has_lb[j] && xB[k] < lb[j] - P_TOL) cB[k] = -1.0;
                    else if (has_ub[j] && xB[k] > ub[j] + P_TOL) cB[k] = 1.0;
                    else cB[k] = 0.0;
                }
            } else {
                for (int k = 0; k < m; ++k) cB[k] = c[B_idx[k]];
            }
            fx_eta_btran(&lu, etas, n_eta, cB, y, w, tmp);
            for (int j = 0; j < n; ++j) {
                if (vstat[j] == FX_VSTAT_BASIC || vstat[j] == FX_VSTAT_FIXED) {
                    sN[j] = 0.0;
                    continue;
                }
                double dot = 0.0;
                for (int t = cptr[j]; t < cptr[j + 1]; ++t) dot += cval[t] * y[crow[t]];
                sN[j] = ((phase == 2) ? c[j] : 0.0) - dot;
            }
            need_recomp = 0;
        }

        /* Pricing: Devex approximate steepest edge (with periodic Bland bursts on heavy stall) */
        int use_bland = (stall_cnt >= 60) && ((stall_cnt % 15) < 4);
        int e_col = -1, dir = 0;
        double best_score = 0.0;

        for (int j = 0; j < n; ++j) {
            int st = vstat[j];
            if (st == FX_VSTAT_BASIC || st == FX_VSTAT_FIXED) continue;
            double sj = sN[j];
            int dj = 0;
            double viol = 0.0;
            if (st == FX_VSTAT_AT_LO && sj < -D_TOL) { dj = 1; viol = -sj; }
            else if (st == FX_VSTAT_AT_UP && sj > D_TOL) { dj = -1; viol = sj; }
            else if (st == FX_VSTAT_FREE && fabs(sj) > D_TOL) { dj = (sj < 0.0) ? 1 : -1; viol = fabs(sj); }
            if (dj == 0) continue;

            if (use_bland) {
                e_col = j; dir = dj; break;
            }
            double sc = (viol * viol) / (w_dev[j] > 1e-4 ? w_dev[j] : 1e-4);
            if (sc > best_score) {
                best_score = sc;
                e_col = j;
                dir = dj;
            }
        }

        if (e_col == -1) {
            if (n_eta > 0) {
                /* Fresh refactorization before confirming optimality / infeasibility! */
                need_fac = 1;
                continue;
            }
            result = (phase == 1) ? FX_ERR_INFEASIBLE : FX_OK;
            break;
        }

        /* FTRAN: d_col = B^{-1} a_e */
        memset(rhs, 0, (size_t)m * sizeof(double));
        for (int t = cptr[e_col]; t < cptr[e_col + 1]; ++t) rhs[crow[t]] = cval[t];
        fx_eta_ftran(&lu, etas, n_eta, rhs, d_col, w);

        /* Step length ratio test: xB[k](theta) = xB[k] - theta * g_k where g_k = dir * d_col[k] */
        double theta_self = (has_lb[e_col] && has_ub[e_col]) ? (ub[e_col] - lb[e_col]) : DBL_MAX;
        int p_pos = -1;
        int leave_stat = FX_VSTAT_AT_LO;
        double theta_step = theta_self;

        if (phase == 2) {
            /* Two-pass Harris ratio test! Pass 1: find relaxed ceiling theta_max */
            double theta_max = theta_self;
            for (int k = 0; k < m; ++k) {
                double gk = dir * d_col[k];
                int j = B_idx[k];
                if (gk > PIV_TOL && has_lb[j]) {
                    double r = (xB[k] - lb[j] + 1e-8) / gk;
                    if (r < theta_max) theta_max = r;
                } else if (gk < -PIV_TOL && has_ub[j]) {
                    double r = (ub[j] - xB[k] + 1e-8) / (-gk);
                    if (r < theta_max) theta_max = r;
                }
            }
            if (theta_max >= DBL_MAX * 0.5) {
                if (n_eta > 0) { need_fac = 1; continue; }
                *unb_e_out = e_col;
                *unb_dir_out = dir;
                result = FX_ERR_UNBOUNDED;
                break;
            }
            /* Pass 2: among candidates achieving <= theta_max, pick LARGEST |gk| (or Bland)! */
            double best_abs_g = 0.0;
            for (int k = 0; k < m; ++k) {
                double gk = dir * d_col[k];
                int j = B_idx[k];
                if (gk > PIV_TOL && has_lb[j]) {
                    double r = (xB[k] - lb[j]) / gk;
                    if (r < 0.0) r = 0.0;
                    if (r <= theta_max + 1e-12) {
                        if (use_bland) {
                            if (p_pos == -1 || j < B_idx[p_pos]) {
                                p_pos = k; leave_stat = FX_VSTAT_AT_LO; theta_step = r;
                            }
                        } else if (gk > best_abs_g) {
                            best_abs_g = gk; p_pos = k; leave_stat = FX_VSTAT_AT_LO; theta_step = r;
                        }
                    }
                } else if (gk < -PIV_TOL && has_ub[j]) {
                    double r = (ub[j] - xB[k]) / (-gk);
                    if (r < 0.0) r = 0.0;
                    if (r <= theta_max + 1e-12) {
                        if (use_bland) {
                            if (p_pos == -1 || j < B_idx[p_pos]) {
                                p_pos = k; leave_stat = FX_VSTAT_AT_UP; theta_step = r;
                            }
                        } else if (-gk > best_abs_g) {
                            best_abs_g = -gk; p_pos = k; leave_stat = FX_VSTAT_AT_UP; theta_step = r;
                        }
                    }
                }
            }
            if (p_pos != -1 && theta_self < theta_step - 1e-9) {
                p_pos = -1;
                theta_step = theta_self;
            }
        } else {
            /* Phase I ratio test: never make an already-feasible basic variable infeasible,
             * AND prefer fixing the farthest violated basic variable that crosses its bound! */
            double feas_ceil = theta_self;
            int feas_p = -1, feas_lstat = FX_VSTAT_AT_LO;
            double feas_g = 0.0;
            for (int k = 0; k < m; ++k) {
                double gk = dir * d_col[k];
                int j = B_idx[k];
                int lo_v = (has_lb[j] && xB[k] < lb[j] - P_TOL);
                int hi_v = (has_ub[j] && xB[k] > ub[j] + P_TOL);
                if (!lo_v && !hi_v) {
                    if (gk > PIV_TOL && has_lb[j]) {
                        double r = (xB[k] - lb[j] + 1e-8) / gk;
                        if (r < feas_ceil - 1e-11 || (fabs(r - feas_ceil) <= 1e-11 && gk > feas_g)) {
                            feas_ceil = r; feas_p = k; feas_lstat = FX_VSTAT_AT_LO; feas_g = gk;
                        }
                    } else if (gk < -PIV_TOL && has_ub[j]) {
                        double r = (ub[j] - xB[k] + 1e-8) / (-gk);
                        if (r < feas_ceil - 1e-11 || (fabs(r - feas_ceil) <= 1e-11 && -gk > feas_g)) {
                            feas_ceil = r; feas_p = k; feas_lstat = FX_VSTAT_AT_UP; feas_g = -gk;
                        }
                    }
                }
            }
            /* Check infeasible variables moving TOWARD feasibility within feas_ceil */
            double best_fix = -1.0;
            int fix_p = -1, fix_lstat = FX_VSTAT_AT_LO;
            for (int k = 0; k < m; ++k) {
                double gk = dir * d_col[k];
                int j = B_idx[k];
                if (has_lb[j] && xB[k] < lb[j] - P_TOL && gk < -PIV_TOL) {
                    double r = (lb[j] - xB[k]) / (-gk);
                    if (r <= feas_ceil + 1e-9 && r > best_fix) {
                        best_fix = r; fix_p = k; fix_lstat = FX_VSTAT_AT_LO;
                    }
                } else if (has_ub[j] && xB[k] > ub[j] + P_TOL && gk > PIV_TOL) {
                    double r = (xB[k] - ub[j]) / gk;
                    if (r <= feas_ceil + 1e-9 && r > best_fix) {
                        best_fix = r; fix_p = k; fix_lstat = FX_VSTAT_AT_UP;
                    }
                }
            }
            if (fix_p != -1) {
                p_pos = fix_p; leave_stat = fix_lstat; theta_step = best_fix;
            } else if (feas_p != -1) {
                p_pos = feas_p; leave_stat = feas_lstat;
                int j = B_idx[feas_p];
                double gk = dir * d_col[feas_p];
                theta_step = (leave_stat == FX_VSTAT_AT_LO) ? (xB[feas_p] - lb[j]) / gk : (ub[j] - xB[feas_p]) / (-gk);
                if (theta_step < 0.0) theta_step = 0.0;
            } else if (theta_self < DBL_MAX * 0.5) {
                p_pos = -1; theta_step = theta_self;
            } else {
                if (n_eta > 0) { need_fac = 1; continue; }
                break;
            }
        }

        /* Case A: BOUND FLIP! (ZERO basis update, ZERO LU update!) */
        if (p_pos == -1) {
            vstat[e_col] = (dir > 0) ? FX_VSTAT_AT_UP : FX_VSTAT_AT_LO;
            for (int k = 0; k < m; ++k) xB[k] -= theta_step * dir * d_col[k];
            (*pivs_out)++;
            if (phase == 1) need_recomp = 1;
            continue;
        }

        double dp = d_col[p_pos];
        if (fabs(dp) < 1e-11) {
            if (n_eta > 0) { need_fac = 1; continue; }
            break;
        }

        /* BTRAN pivot row for exact Devex weight update & Phase-II reduced-cost update! */
        memset(rhs, 0, (size_t)m * sizeof(double));
        rhs[p_pos] = 1.0;
        fx_eta_btran(&lu, etas, n_eta, rhs, u_row, w, tmp);

        /* Compute exact Devex norm of entering column on current reference framework */
        double exact_w_e = ref[e_col] ? 1.0 : 0.0;
        for (int k = 0; k < m; ++k) {
            if (ref[B_idx[k]]) exact_w_e += d_col[k] * d_col[k];
        }
        if (exact_w_e < 1e-4) exact_w_e = 1.0;

        /* Update primal basic values xB */
        double x_e_old = (vstat[e_col] == FX_VSTAT_AT_LO) ? lb[e_col]
                       : ((vstat[e_col] == FX_VSTAT_AT_UP) ? ub[e_col] : 0.0);
        for (int k = 0; k < m; ++k) xB[k] -= theta_step * dir * d_col[k];
        xB[p_pos] = x_e_old + theta_step * dir;

        /* Update Phase-II reduced costs sN and Devex weights w_dev */
        int leave_col = B_idx[p_pos];
        double mult_s = sN[e_col] / dp;
        double inv_dp2 = 1.0 / (dp * dp);
        for (int j = 0; j < n; ++j) {
            if (vstat[j] == FX_VSTAT_BASIC || vstat[j] == FX_VSTAT_FIXED) continue;
            double tj = 0.0;
            for (int t = cptr[j]; t < cptr[j + 1]; ++t) tj += u_row[crow[t]] * cval[t];
            if (tj != 0.0) {
                if (phase == 2) sN[j] -= mult_s * tj;
                double w_cand = (tj * tj) * inv_dp2 * exact_w_e;
                if (w_cand > w_dev[j]) w_dev[j] = w_cand;
            }
        }
        sN[leave_col] = -mult_s;
        sN[e_col] = 0.0;
        w_dev[leave_col] = fmax(1.0, inv_dp2 * exact_w_e);

        /* Swap basis & update statuses */
        vstat[leave_col] = leave_stat;
        if (has_lb[leave_col] && has_ub[leave_col] && fabs(ub[leave_col] - lb[leave_col]) < 1e-14) {
            vstat[leave_col] = FX_VSTAT_FIXED;
        }
        B_idx[p_pos] = e_col;
        vstat[e_col] = FX_VSTAT_BASIC;
        (*pivs_out)++;

        /* Reset Devex reference framework periodically to keep weights razor sharp */
        if (++devex_age >= 500 || exact_w_e > 1e12) {
            for (int j = 0; j < n; ++j) {
                w_dev[j] = 1.0;
                ref[j] = (vstat[j] != FX_VSTAT_BASIC) ? 1 : 0;
            }
            devex_age = 0;
        }

        /* Track progress to trigger Bland anti-cycling bursts only when genuinely stalled */
        if (theta_step > 1e-10) {
            stall_cnt = 0;
        } else {
            stall_cnt++;
        }
        (void)prev_metric;

        /* Append eta vector or mark refactorization */
        if (fabs(dp) < 1e-5) {
            need_fac = 1;
        } else {
            int ecnt = 0;
            for (int k = 0; k < m; ++k) if (k != p_pos && fabs(d_col[k]) > 1e-14) ++ecnt;
            fx_eta_f64_t *et = &etas[n_eta++];
            et->p = p_pos;
            et->inv_dp = 1.0 / dp;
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
    free(xB); free(b_eff); free(cB); free(y); free(sN); free(w_dev); free(ref);
    free(rhs); free(d_col); free(u_row); free(w); free(tmp);
    return result;
}

/* Exact GMP bounded revised simplex polish for final 1-few degenerate rational pivots */
static int fx_bounded_exact_polish_mpq(int m, int n,
                                       const int *A_cptr, const int *A_ridx, const mpq_t *A_val,
                                       const mpq_t *b, const mpq_t *c,
                                       const mpq_t *lb, const mpq_t *ub,
                                       const uint8_t *has_lb, const uint8_t *has_ub,
                                       int *B_idx, int *vstat,
                                       mpq_t *x_out, mpq_t *y_out, mpq_t *s_out,
                                       int max_pivots, int *pivs_done) {
    *pivs_done = 0;
    mpq_t *rhs_col = fx_mpq_alloc((size_t)m);
    mpq_t *d_col   = fx_mpq_alloc((size_t)m);
    mpq_t tmp, best_rat, diff;
    mpq_init(tmp); mpq_init(best_rat); mpq_init(diff);

    int certified = 0;
    for (int step = 0; step < max_pivots; ++step) {
        int pok = 0, dok = 0;
        int rc = fx_bounded_eval_basis_mpq(m, n, A_cptr, A_ridx, A_val, b, c, lb, ub, has_lb, has_ub,
                                           B_idx, vstat, x_out, y_out, s_out, &pok, &dok);
        if (rc != FX_OK) break;
        if (pok && dok) { certified = 1; break; }
        if (!pok) break; /* Exact primal polish requires primal feasibility */

        /* Pick entering column (Bland after 10 steps) */
        int e_col = -1, dir = 0;
        for (int j = 0; j < n; ++j) {
            int st = vstat[j];
            if (st == FX_VSTAT_BASIC || st == FX_VSTAT_FIXED) continue;
            int sg = mpq_sgn(s_out[j]);
            int dj = 0;
            if (st == FX_VSTAT_AT_LO && sg < 0) dj = 1;
            else if (st == FX_VSTAT_AT_UP && sg > 0) dj = -1;
            else if (st == FX_VSTAT_FREE && sg != 0) dj = (sg < 0) ? 1 : -1;
            if (dj != 0) {
                e_col = j; dir = dj; break;
            }
        }
        if (e_col == -1) break;

        int *AB_cptr = NULL, *AB_ridx = NULL, nnz_B = 0;
        mpq_t *AB_val = NULL;
        build_basis_csc_mpq(m, A_cptr, A_ridx, A_val, B_idx, &AB_cptr, &AB_ridx, &AB_val, &nnz_B);
        for (int i = 0; i < m; ++i) mpq_set_ui(rhs_col[i], 0, 1);
        for (int t = A_cptr[e_col]; t < A_cptr[e_col + 1]; ++t) mpq_set(rhs_col[A_ridx[t]], A_val[t]);
        int drc = fx_mpq_solve_dixon_sparse_pair(m, AB_cptr, AB_ridx, AB_val, rhs_col, NULL, d_col, NULL);
        free(AB_cptr); free(AB_ridx);
        fx_mpq_free(AB_val, (size_t)(nnz_B > 0 ? nnz_B : 1));
        if (drc != FX_OK) break;

        int has_r = 0, p_pos = -1, leave_st = FX_VSTAT_AT_LO;
        if (has_lb[e_col] && has_ub[e_col]) {
            mpq_sub(best_rat, ub[e_col], lb[e_col]);
            has_r = 1;
        }
        for (int k = 0; k < m; ++k) {
            int j = B_idx[k];
            if (dir < 0) mpq_neg(d_col[k], d_col[k]);
            int sg = mpq_sgn(d_col[k]);
            if (sg > 0 && has_lb[j]) {
                mpq_sub(diff, x_out[j], lb[j]);
                mpq_div(tmp, diff, d_col[k]);
                if (!has_r || mpq_cmp(tmp, best_rat) < 0 ||
                    (mpq_cmp(tmp, best_rat) == 0 && (p_pos == -1 || j < B_idx[p_pos]))) {
                    mpq_set(best_rat, tmp); p_pos = k; leave_st = FX_VSTAT_AT_LO; has_r = 1;
                }
            } else if (sg < 0 && has_ub[j]) {
                mpq_sub(diff, ub[j], x_out[j]);
                mpq_neg(tmp, d_col[k]);
                mpq_div(tmp, diff, tmp);
                if (!has_r || mpq_cmp(tmp, best_rat) < 0 ||
                    (mpq_cmp(tmp, best_rat) == 0 && (p_pos == -1 || j < B_idx[p_pos]))) {
                    mpq_set(best_rat, tmp); p_pos = k; leave_st = FX_VSTAT_AT_UP; has_r = 1;
                }
            }
        }
        if (!has_r) break;
        if (p_pos == -1) {
            vstat[e_col] = (dir > 0) ? FX_VSTAT_AT_UP : FX_VSTAT_AT_LO;
        } else {
            int lcol = B_idx[p_pos];
            vstat[lcol] = (has_lb[lcol] && has_ub[lcol] && mpq_equal(lb[lcol], ub[lcol]))
                          ? FX_VSTAT_FIXED : leave_st;
            B_idx[p_pos] = e_col;
            vstat[e_col] = FX_VSTAT_BASIC;
        }
        (*pivs_done)++;
    }

    mpq_clear(tmp); mpq_clear(best_rat); mpq_clear(diff);
    fx_mpq_free(rhs_col, (size_t)m);
    fx_mpq_free(d_col, (size_t)m);
    return certified ? FX_OK : FX_ERR_NO_CONVERGE;
}

typedef struct {
    int col;
    int deg;
    int is_free;
} crash_col_t;

static int cmp_crash_col(const void *a, const void *b) {
    const crash_col_t *ca = (const crash_col_t *)a;
    const crash_col_t *cb = (const crash_col_t *)b;
    /* Prefer free columns, then singleton/slack columns, then sparsest columns! */
    if (ca->is_free != cb->is_free) return cb->is_free - ca->is_free;
    if (ca->deg != cb->deg) return ca->deg - cb->deg;
    return ca->col - cb->col;
}

FX_API int fx_solve_lp_bounded_str(int m, int n, int nnz,
                                   const int *row_idx, const int *col_idx,
                                   const char *const *val_str,
                                   const char *const *b_str,
                                   const char *const *c_str,
                                   const char *const *lb_str,
                                   const char *const *ub_str,
                                   const int *warm_B_opt,
                                   const int *warm_vstat_opt,
                                   int *B_out, int *vstat_out,
                                   char **x_str_out, char **y_str_out,
                                   char **ray_str_out, char **obj_str_out,
                                   fx_lp_stats_t *stats) {
    double t_start = fx_now_ms();
    memset(stats, 0, sizeof(*stats));
    if (m <= 0 || n < m || nnz < 0) return FX_ERR_INVALID_ARG;

    /* Build CSC in exact GMP mpq_t */
    int *cptr = (int *)calloc((size_t)(n + 1), sizeof(int));
    for (int t = 0; t < nnz; ++t) {
        if (row_idx[t] < 0 || row_idx[t] >= m || col_idx[t] < 0 || col_idx[t] >= n) {
            free(cptr); return FX_ERR_INVALID_ARG;
        }
        cptr[col_idx[t] + 1]++;
    }
    for (int j = 0; j < n; ++j) cptr[j + 1] += cptr[j];

    int *crow = (int *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(int));
    mpq_t *cval_q = fx_mpq_alloc((size_t)(nnz > 0 ? nnz : 1));
    int *cpos = (int *)malloc((size_t)n * sizeof(int));
    memcpy(cpos, cptr, (size_t)n * sizeof(int));

    mpq_t parsed;
    mpq_init(parsed);
    for (int t = 0; t < nnz; ++t) {
        if (fx_mpq_set_from_str(parsed, val_str[t]) != FX_OK) {
            mpq_clear(parsed); free(cptr); free(crow); free(cpos);
            fx_mpq_free(cval_q, (size_t)(nnz > 0 ? nnz : 1));
            return FX_ERR_INVALID_ARG;
        }
        int dst = cpos[col_idx[t]]++;
        crow[dst] = row_idx[t];
        mpq_set(cval_q[dst], parsed);
    }
    mpq_clear(parsed);
    free(cpos);

    mpq_t *b   = fx_mpq_alloc((size_t)m);
    mpq_t *c   = fx_mpq_alloc((size_t)n);
    mpq_t *lb  = fx_mpq_alloc((size_t)n);
    mpq_t *ub  = fx_mpq_alloc((size_t)n);
    mpq_t *x   = fx_mpq_alloc((size_t)n);
    mpq_t *y   = fx_mpq_alloc((size_t)m);
    mpq_t *s   = fx_mpq_alloc((size_t)n);
    mpq_t *ray = fx_mpq_alloc((size_t)n);
    uint8_t *has_lb = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
    uint8_t *has_ub = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));

    for (int i = 0; i < m; ++i) fx_mpq_set_from_str(b[i], b_str[i]);
    for (int j = 0; j < n; ++j) fx_mpq_set_from_str(c[j], c_str[j]);

    int triv_infeas = 0;
    for (int j = 0; j < n; ++j) {
        if (lb_str && lb_str[j] != NULL && lb_str[j][0] != '\0') {
            fx_mpq_set_from_str(lb[j], lb_str[j]);
            has_lb[j] = 1;
        }
        if (ub_str && ub_str[j] != NULL && ub_str[j][0] != '\0') {
            fx_mpq_set_from_str(ub[j], ub_str[j]);
            has_ub[j] = 1;
        }
        if (has_lb[j] && has_ub[j] && mpq_cmp(lb[j], ub[j]) > 0) triv_infeas = 1;
    }

    int *vstat = (int *)malloc((size_t)n * sizeof(int));
    int final_status = FX_ERR_NO_CONVERGE;
    int certified = 0;

    if (triv_infeas) {
        /* Trivially inconsistent bounds (lb[j] > ub[j]): y = 0 is exact Farkas certificate! */
        for (int i = 0; i < m; ++i) mpq_set_ui(y[i], 0, 1);
        final_status = FX_ERR_INFEASIBLE;
        certified = 1;
    }

    /* Fast path 0: Full warm basis + warm_vstat -> instant ONE-SHOT 61-bit Sparse Dixon certify! */
    if (!certified && warm_B_opt != NULL && warm_vstat_opt != NULL) {
        int all_ok = 1;
        for (int k = 0; k < m; ++k) {
            if (warm_B_opt[k] < 0 || warm_B_opt[k] >= n) { all_ok = 0; break; }
        }
        if (all_ok) {
            double tv0 = fx_now_ms();
            memcpy(B_out, warm_B_opt, (size_t)m * sizeof(int));
            memcpy(vstat, warm_vstat_opt, (size_t)n * sizeof(int));
            int pok = 0, dok = 0;
            int rc = fx_bounded_eval_basis_mpq(m, n, cptr, crow, cval_q, b, c, lb, ub, has_lb, has_ub,
                                               B_out, vstat, x, y, s, &pok, &dok);
            stats->exact_ms += (fx_now_ms() - tv0);
            if (rc == FX_OK && pok && dok) {
                certified = 1;
                final_status = FX_OK;
                stats->rounds = 1;
            }
        }
    }

    /* Path 1: Float64 Native Bounded Devex Simplex + 61-bit M61 Sparse Dixon Certification */
    if (!certified) {
        stats->rounds = 1;
        double te0 = fx_now_ms();
        double *b_f    = (double *)malloc((size_t)m * sizeof(double));
        double *c_f    = (double *)malloc((size_t)n * sizeof(double));
        double *lb_f   = (double *)calloc((size_t)n, sizeof(double));
        double *ub_f   = (double *)calloc((size_t)n, sizeof(double));
        double *cval_f = (double *)malloc((size_t)(nnz > 0 ? nnz : 1) * sizeof(double));
        double *rmax   = (double *)calloc((size_t)m, sizeof(double));

        for (int i = 0; i < m; ++i) b_f[i] = mpq_get_d(b[i]);
        for (int j = 0; j < n; ++j) {
            c_f[j] = mpq_get_d(c[j]);
            if (has_lb[j]) lb_f[j] = mpq_get_d(lb[j]);
            if (has_ub[j]) ub_f[j] = mpq_get_d(ub[j]);
        }
        for (int t = 0; t < nnz; ++t) {
            double v = mpq_get_d(cval_q[t]);
            cval_f[t] = v;
            if (fabs(v) > rmax[crow[t]]) rmax[crow[t]] = fabs(v);
        }
        for (int i = 0; i < m; ++i) {
            if (rmax[i] > 1e-12) b_f[i] /= rmax[i];
            else rmax[i] = 1.0;
        }
        for (int t = 0; t < nnz; ++t) cval_f[t] /= rmax[crow[t]];
        free(rmax);
        stats->exact_ms += (fx_now_ms() - te0);

        /* Build starting basis (prioritizing warm_B_opt if given, else crash basis: free & singletons first!) */
        int *order = (int *)malloc((size_t)n * sizeof(int));
        uint8_t *seen = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
        int opos = 0;
        if (warm_B_opt != NULL) {
            for (int k = 0; k < m; ++k) {
                int col = warm_B_opt[k];
                if (col >= 0 && col < n && !seen[col]) { seen[col] = 1; order[opos++] = col; }
            }
        }
        crash_col_t *ccols = (crash_col_t *)malloc((size_t)n * sizeof(crash_col_t));
        int ncc = 0;
        for (int j = 0; j < n; ++j) {
            if (seen[j]) continue;
            int is_fix = (has_lb[j] && has_ub[j] && mpq_equal(lb[j], ub[j]));
            ccols[ncc].col = j;
            ccols[ncc].deg = is_fix ? (m + 100) : (cptr[j + 1] - cptr[j]);
            ccols[ncc].is_free = (!has_lb[j] && !has_ub[j]) ? 1 : 0;
            ncc++;
        }
        qsort(ccols, (size_t)ncc, sizeof(crash_col_t), cmp_crash_col);
        for (int t = 0; t < ncc; ++t) order[opos++] = ccols[t].col;
        free(ccols); free(seen);

        double ti0 = fx_now_ms();
        int bas_ok = (fx_select_independent_basis_sparse_f64(m, n, cptr, crow, cval_f, order, B_out) == FX_OK);
        free(order);

        if (bas_ok) {
            /* Set initial vstat consistent with B_out (honoring warm_vstat_opt for nonbasics!) */
            uint8_t *in_B = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
            for (int k = 0; k < m; ++k) in_B[B_out[k]] = 1;
            for (int j = 0; j < n; ++j) {
                if (in_B[j]) {
                    vstat[j] = FX_VSTAT_BASIC;
                } else if (has_lb[j] && has_ub[j] && mpq_equal(lb[j], ub[j])) {
                    vstat[j] = FX_VSTAT_FIXED;
                } else if (warm_vstat_opt != NULL && warm_vstat_opt[j] != FX_VSTAT_BASIC) {
                    int ws = warm_vstat_opt[j];
                    if (ws == FX_VSTAT_AT_UP && has_ub[j]) vstat[j] = FX_VSTAT_AT_UP;
                    else if (ws == FX_VSTAT_AT_LO && has_lb[j]) vstat[j] = FX_VSTAT_AT_LO;
                    else if (has_lb[j]) vstat[j] = FX_VSTAT_AT_LO;
                    else if (has_ub[j]) vstat[j] = FX_VSTAT_AT_UP;
                    else vstat[j] = FX_VSTAT_FREE;
                } else if (has_lb[j]) {
                    vstat[j] = FX_VSTAT_AT_LO;
                } else if (has_ub[j]) {
                    vstat[j] = FX_VSTAT_AT_UP;
                } else {
                    vstat[j] = FX_VSTAT_FREE;
                }
            }
            free(in_B);

            int unb_e = -1, unb_dir = 0, pivs = 0;
            int max_p = (m <= 300) ? 4000 : 12000;
            int s_rc = fx_bounded_simplex_f64(m, n, cptr, crow, cval_f, b_f, c_f,
                                              lb_f, ub_f, has_lb, has_ub,
                                              B_out, vstat, max_p, 8000.0,
                                              &unb_e, &unb_dir, &pivs);
            stats->ipm_ms += (fx_now_ms() - ti0);
            stats->total_ipm_iters = pivs;

            double tv0 = fx_now_ms();
            if (s_rc == FX_OK) {
                int pok = 0, dok = 0;
                int erc = fx_bounded_eval_basis_mpq(m, n, cptr, crow, cval_q, b, c, lb, ub, has_lb, has_ub,
                                                    B_out, vstat, x, y, s, &pok, &dok);
                if (erc == FX_OK && pok && dok) {
                    certified = 1;
                    final_status = FX_OK;
                } else if (erc == FX_OK) {
                    int epivs = 0;
                    if (fx_bounded_exact_polish_mpq(m, n, cptr, crow, cval_q, b, c, lb, ub, has_lb, has_ub,
                                                    B_out, vstat, x, y, s, 25, &epivs) == FX_OK) {
                        certified = 1;
                        final_status = FX_OK;
                    }
                    stats->cleanup_steps += epivs;
                }
            } else if (s_rc == FX_ERR_INFEASIBLE) {
                if (fx_bounded_certify_farkas_mpq(m, n, cptr, crow, cval_q, b, lb, ub, has_lb, has_ub,
                                                  B_out, vstat, y) == FX_OK) {
                    certified = 1;
                    final_status = FX_ERR_INFEASIBLE;
                }
            } else if (s_rc == FX_ERR_UNBOUNDED) {
                if (fx_bounded_certify_unbounded_mpq(m, n, cptr, crow, cval_q, b, c, lb, ub, has_lb, has_ub,
                                                     B_out, vstat, unb_e, unb_dir, x, ray) == FX_OK) {
                    certified = 1;
                    final_status = FX_ERR_UNBOUNDED;
                }
            }
            stats->exact_ms += (fx_now_ms() - tv0);
        }

        free(b_f); free(c_f); free(lb_f); free(ub_f); free(cval_f);
    }

    stats->certified_exact = certified;
    stats->status = final_status;
    if (vstat_out) memcpy(vstat_out, vstat, (size_t)n * sizeof(int));

    if (certified) {
        if (final_status == FX_OK) {
            if (x_str_out) for (int j = 0; j < n; ++j) x_str_out[j] = fx_mpq_to_new_str(x[j]);
            if (y_str_out) for (int i = 0; i < m; ++i) y_str_out[i] = fx_mpq_to_new_str(y[i]);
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
        } else if (final_status == FX_ERR_INFEASIBLE) {
            if (y_str_out) for (int i = 0; i < m; ++i) y_str_out[i] = fx_mpq_to_new_str(y[i]);
        } else if (final_status == FX_ERR_UNBOUNDED) {
            if (x_str_out)   for (int j = 0; j < n; ++j) x_str_out[j] = fx_mpq_to_new_str(x[j]);
            if (ray_str_out) for (int j = 0; j < n; ++j) ray_str_out[j] = fx_mpq_to_new_str(ray[j]);
        }
    }

    free(vstat); free(has_lb); free(has_ub); free(cptr); free(crow);
    fx_mpq_free(cval_q, (size_t)(nnz > 0 ? nnz : 1));
    fx_mpq_free(b, (size_t)m); fx_mpq_free(c, (size_t)n);
    fx_mpq_free(lb, (size_t)n); fx_mpq_free(ub, (size_t)n);
    fx_mpq_free(x, (size_t)n); fx_mpq_free(y, (size_t)m);
    fx_mpq_free(s, (size_t)n); fx_mpq_free(ray, (size_t)n);
    stats->elapsed_ms = fx_now_ms() - t_start;
    return final_status;
}
