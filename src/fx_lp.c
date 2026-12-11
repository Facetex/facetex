#define FACETEX_BUILD_DLL
#include "facetex.h"

#include <stdlib.h>
#include <string.h>
#include <math.h>

/* ============================================================================
 * 1. Exact GMP Basis Evaluator & Zero-False-Positive KKT Certificate
 * ========================================================================== */

int fx_lp_eval_basis_mpq(int m, int n, const mpq_t *A, const mpq_t *b, const mpq_t *c,
                         const int *B_idx, mpq_t *x_out, mpq_t *y_out, mpq_t *s_out,
                         int *primal_ok, int *dual_ok) {
    *primal_ok = 0;
    *dual_ok = 0;

    mpq_t *AB  = fx_mpq_alloc((size_t)m * (size_t)m);
    mpq_t *ABt = fx_mpq_alloc((size_t)m * (size_t)m);
    mpq_t *cB  = fx_mpq_alloc((size_t)m);
    mpq_t *xB  = fx_mpq_alloc((size_t)m);
    uint8_t *in_B = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));

    if (!AB || !ABt || !cB || !xB || !in_B) {
        fx_mpq_free(AB, (size_t)m * (size_t)m);
        fx_mpq_free(ABt, (size_t)m * (size_t)m);
        fx_mpq_free(cB, (size_t)m);
        fx_mpq_free(xB, (size_t)m);
        free(in_B);
        return FX_ERR_ALLOC;
    }

    for (int j = 0; j < m; ++j) {
        int col = B_idx[j];
        if (col < 0 || col >= n || in_B[col]) {
            fx_mpq_free(AB, (size_t)m * (size_t)m);
            fx_mpq_free(ABt, (size_t)m * (size_t)m);
            fx_mpq_free(cB, (size_t)m);
            fx_mpq_free(xB, (size_t)m);
            free(in_B);
            return FX_ERR_INVALID_ARG;
        }
        in_B[col] = 1;
        mpq_set(cB[j], c[col]);
        for (int i = 0; i < m; ++i) {
            mpq_set(AB[(size_t)i * m + j], A[(size_t)i * n + col]);
            mpq_set(ABt[(size_t)j * m + i], A[(size_t)i * n + col]);
        }
    }

    int rc1 = fx_mpq_solve_linear(m, AB, b, xB);
    int rc2 = (rc1 == FX_OK) ? fx_mpq_solve_linear(m, ABt, cB, y_out) : rc1;

    if (rc1 == FX_OK && rc2 == FX_OK) {
        for (int j = 0; j < n; ++j) {
            mpq_set_ui(x_out[j], 0, 1);
            mpq_set_ui(s_out[j], 0, 1);
        }
        int pok = 1;
        for (int j = 0; j < m; ++j) {
            mpq_set(x_out[B_idx[j]], xB[j]);
            if (mpq_sgn(xB[j]) < 0) pok = 0;
        }
        int dok = 1;
        mpq_t prod, dot;
        mpq_init(prod);
        mpq_init(dot);
        for (int j = 0; j < n; ++j) {
            if (in_B[j]) {
                mpq_set_ui(s_out[j], 0, 1);
            } else {
                mpq_set_ui(dot, 0, 1);
                for (int i = 0; i < m; ++i) {
                    if (mpq_sgn(A[(size_t)i * n + j]) != 0 && mpq_sgn(y_out[i]) != 0) {
                        mpq_mul(prod, A[(size_t)i * n + j], y_out[i]);
                        mpq_add(dot, dot, prod);
                    }
                }
                mpq_sub(s_out[j], c[j], dot);
                if (mpq_sgn(s_out[j]) < 0) dok = 0;
            }
        }
        mpq_clear(prod);
        mpq_clear(dot);
        *primal_ok = pok;
        *dual_ok = dok;
    }

    fx_mpq_free(AB, (size_t)m * (size_t)m);
    fx_mpq_free(ABt, (size_t)m * (size_t)m);
    fx_mpq_free(cB, (size_t)m);
    fx_mpq_free(xB, (size_t)m);
    free(in_B);
    return (rc1 == FX_OK && rc2 == FX_OK) ? FX_OK : FX_ERR_SINGULAR;
}

/* ============================================================================
 * 2. Fast AVX2-Friendly Float64 Mehrotra Primal-Dual IPM Probe for LP
 *    min c^T x  s.t. A x = b, x >= 0  (normal equations A D A^T dy = rhs)
 * ========================================================================== */

static int lp_ipm_probe_f64(int m, int n, const double *A, const double *b, const double *c,
                            double tol, int max_iters,
                            double *x, double *y, double *s, int *iters_out) {
    /* Build sparse CSR + CSC views of A once -> O(nnz) matvecs & O(sum nnz(col)^2) A D A^T! */
    size_t nnz = 0;
    for (int i = 0; i < m; ++i) {
        const double *row = A + (size_t)i * n;
        for (int j = 0; j < n; ++j) if (row[j] != 0.0) ++nnz;
    }
    int *rptr = (int *)malloc((size_t)(m + 1) * sizeof(int));
    int *rcol = (int *)malloc((nnz > 0 ? nnz : 1) * sizeof(int));
    double *rval = (double *)malloc((nnz > 0 ? nnz : 1) * sizeof(double));
    int *cptr = (int *)calloc((size_t)(n + 1), sizeof(int));
    int *crow = (int *)malloc((nnz > 0 ? nnz : 1) * sizeof(int));
    double *cval = (double *)malloc((nnz > 0 ? nnz : 1) * sizeof(double));

    size_t p = 0;
    double anorm = 0.0, bnorm = 0.0, cnorm = 0.0;
    for (int i = 0; i < m; ++i) {
        rptr[i] = (int)p;
        double rs = 0.0;
        const double *row = A + (size_t)i * n;
        for (int j = 0; j < n; ++j) {
            double v = row[j];
            if (v != 0.0) {
                rcol[p] = j;
                rval[p] = v;
                ++p;
                rs += fabs(v);
                cptr[j + 1]++;
            }
        }
        if (rs > anorm) anorm = rs;
        if (fabs(b[i]) > bnorm) bnorm = fabs(b[i]);
    }
    rptr[m] = (int)p;
    for (int j = 0; j < n; ++j) {
        cptr[j + 1] += cptr[j];
        if (fabs(c[j]) > cnorm) cnorm = fabs(c[j]);
    }
    int *cpos = (int *)malloc((size_t)n * sizeof(int));
    memcpy(cpos, cptr, (size_t)n * sizeof(int));
    for (int i = 0; i < m; ++i) {
        for (int t = rptr[i]; t < rptr[i + 1]; ++t) {
            int j = rcol[t];
            int dst = cpos[j]++;
            crow[dst] = i;
            cval[dst] = rval[t];
        }
    }
    free(cpos);

    double rho = fmax(2.0, fmax(bnorm, cnorm) / fmax(1.0, anorm) * 2.0 + 1.0);
    for (int j = 0; j < n; ++j) {
        x[j] = rho;
        s[j] = rho;
    }
    for (int i = 0; i < m; ++i) y[i] = 0.0;

    double *M_ne   = (double *)malloc((size_t)m * (size_t)m * sizeof(double));
    double *L_ne   = (double *)malloc((size_t)m * (size_t)m * sizeof(double));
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
    int    *piv    = (int *)malloc((size_t)m * sizeof(int));

    if (!M_ne || !L_ne || !d_vec || !rp || !rd || !rhs_y ||
        !dx_aff || !dy_aff || !ds_aff || !dx || !dy || !ds || !piv) {
        free(rptr); free(rcol); free(rval); free(cptr); free(crow); free(cval);
        free(M_ne); free(L_ne); free(d_vec); free(rp); free(rd); free(rhs_y);
        free(dx_aff); free(dy_aff); free(ds_aff); free(dx); free(dy); free(ds); free(piv);
        return FX_ERR_ALLOC;
    }

    int it_done = 0;
    for (int it = 1; it <= max_iters; ++it) {
        it_done = it;
        /* Sparse rp = b - A x */
        double rp_inf = 0.0;
        for (int i = 0; i < m; ++i) {
            double ax = 0.0;
            for (int t = rptr[i]; t < rptr[i + 1]; ++t) ax += rval[t] * x[rcol[t]];
            rp[i] = b[i] - ax;
            if (fabs(rp[i]) > rp_inf) rp_inf = fabs(rp[i]);
        }
        /* Sparse rd = c - A^T y - s */
        double rd_inf = 0.0;
        double comp = 0.0;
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
        if (mu <= tol && rel_p <= tol * 10.0 && rel_d <= tol * 10.0) {
            break;
        }
        if (isnan(mu) || isinf(mu) || mu > 1e30) break;

        for (int j = 0; j < n; ++j) {
            double dj = x[j] / fmax(s[j], 1e-18);
            if (dj > 1e14) dj = 1e14;
            if (dj < 1e-14) dj = 1e-14;
            d_vec[j] = dj;
        }

        /* Sparse rank-1 accumulation of symmetric M_ne = sum_j d_j * a_j a_j^T! */
        memset(M_ne, 0, (size_t)m * (size_t)m * sizeof(double));
        for (int j = 0; j < n; ++j) {
            double dj = d_vec[j];
            int c0 = cptr[j], c1 = cptr[j + 1];
            for (int a = c0; a < c1; ++a) {
                int ri = crow[a];
                double d_ai = dj * cval[a];
                double *restrict mrow = M_ne + (size_t)ri * m;
                for (int b_i = c0; b_i <= a; ++b_i) {
                    mrow[crow[b_i]] += d_ai * cval[b_i];
                }
            }
        }
        for (int i = 0; i < m; ++i) {
            for (int k = 0; k < i; ++k) {
                M_ne[(size_t)k * m + i] = M_ne[(size_t)i * m + k];
            }
        }

        int use_chol = 0;
        double reg = 1e-13;
        for (int attempt = 0; attempt < 4; ++attempt) {
            memcpy(L_ne, M_ne, (size_t)m * (size_t)m * sizeof(double));
            if (attempt > 0) {
                for (int i = 0; i < m; ++i) L_ne[(size_t)i * m + i] += reg;
                reg *= 100.0;
            }
            if (fx_chol_factor_f64(m, L_ne) == FX_OK) {
                use_chol = 1;
                break;
            }
        }
        if (!use_chol) {
            memcpy(L_ne, M_ne, (size_t)m * (size_t)m * sizeof(double));
            for (int i = 0; i < m; ++i) L_ne[(size_t)i * m + i] += 1e-10;
            if (fx_lu_factor_f64(m, L_ne, piv) != FX_OK) break;
        }

        /* Step 1: Sparse affine-scaling predictor */
        for (int i = 0; i < m; ++i) {
            double sum = rp[i];
            for (int t = rptr[i]; t < rptr[i + 1]; ++t) {
                int j = rcol[t];
                sum += rval[t] * (d_vec[j] * rd[j] + x[j]);
            }
            rhs_y[i] = sum;
        }
        if (use_chol) fx_chol_solve_f64(m, L_ne, rhs_y, dy_aff);
        else          fx_lu_solve_f64(m, L_ne, piv, rhs_y, dy_aff);

        for (int j = 0; j < n; ++j) {
            double atdy = 0.0;
            for (int t = cptr[j]; t < cptr[j + 1]; ++t) atdy += cval[t] * dy_aff[crow[t]];
            ds_aff[j] = rd[j] - atdy;
            dx_aff[j] = -x[j] - d_vec[j] * ds_aff[j];
        }

        double ap_aff = 1.0, ad_aff = 1.0;
        for (int j = 0; j < n; ++j) {
            if (dx_aff[j] < 0.0) {
                double a = -x[j] / dx_aff[j];
                if (a < ap_aff) ap_aff = a;
            }
            if (ds_aff[j] < 0.0) {
                double a = -s[j] / ds_aff[j];
                if (a < ad_aff) ad_aff = a;
            }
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

        /* Step 2: Sparse Mehrotra corrector (reusing Cholesky/LU factors!) */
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
        if (use_chol) fx_chol_solve_f64(m, L_ne, rhs_y, dy);
        else          fx_lu_solve_f64(m, L_ne, piv, rhs_y, dy);

        for (int j = 0; j < n; ++j) {
            double atdy = 0.0;
            for (int t = cptr[j]; t < cptr[j + 1]; ++t) atdy += cval[t] * dy[crow[t]];
            ds[j] = rd[j] - atdy;
            double rc_j = sigma * mu - x[j] * s[j] - dx_aff[j] * ds_aff[j];
            dx[j] = (rc_j - x[j] * ds[j]) / fmax(s[j], 1e-18);
        }

        double ap = 1.0, ad = 1.0;
        for (int j = 0; j < n; ++j) {
            if (dx[j] < 0.0) {
                double a = 0.99 * (-x[j] / dx[j]);
                if (a < ap) ap = a;
            }
            if (ds[j] < 0.0) {
                double a = 0.99 * (-s[j] / ds[j]);
                if (a < ad) ad = a;
            }
        }
        if (ap < 1e-8 && ad < 1e-8) break;

        for (int j = 0; j < n; ++j) {
            x[j] += ap * dx[j];
            s[j] += ad * ds[j];
            if (x[j] < 1e-16) x[j] = 1e-16;
            if (s[j] < 1e-16) s[j] = 1e-16;
        }
        for (int i = 0; i < m; ++i) {
            y[i] += ad * dy[i];
        }
    }

    *iters_out = it_done;
    free(rptr); free(rcol); free(rval); free(cptr); free(crow); free(cval);
    free(M_ne); free(L_ne); free(d_vec); free(rp); free(rd); free(rhs_y);
    free(dx_aff); free(dy_aff); free(ds_aff); free(dx); free(dy); free(ds); free(piv);
    return FX_OK;
}

/* ============================================================================
 * 3. Basis Extraction & Exact GMP Primal/Dual Simplex Polish (Bland's Rule)
 * ========================================================================== */

typedef struct {
    int    idx;
    double score;
} fx_col_score_t;

static int cmp_col_score_desc(const void *a, const void *b) {
    double sa = ((const fx_col_score_t *)a)->score;
    double sb = ((const fx_col_score_t *)b)->score;
    if (sb > sa) return 1;
    if (sb < sa) return -1;
    return ((const fx_col_score_t *)a)->idx - ((const fx_col_score_t *)b)->idx;
}

/* Select m linearly independent columns of A (m x n) prioritized by `order[0..n-1]` */
static int select_independent_basis_f64(int m, int n, const double *A,
                                        const int *order, int *B_out) {
    /* Modified Gram-Schmidt with re-orthogonalization */
    double *Q = (double *)malloc((size_t)m * (size_t)m * sizeof(double));
    double *v = (double *)malloc((size_t)m * sizeof(double));
    if (!Q || !v) { free(Q); free(v); return FX_ERR_ALLOC; }

    int found = 0;
    for (int t = 0; t < n && found < m; ++t) {
        int col = order[t];
        double norm0 = 0.0;
        for (int i = 0; i < m; ++i) {
            v[i] = A[(size_t)i * n + col];
            norm0 += v[i] * v[i];
        }
        norm0 = sqrt(norm0);
        if (norm0 < 1e-14) continue;

        /* Two passes of MGS for numerical stability */
        for (int pass = 0; pass < 2; ++pass) {
            for (int k = 0; k < found; ++k) {
                const double *qk = Q + (size_t)k * m;
                double dot = 0.0;
                for (int i = 0; i < m; ++i) dot += qk[i] * v[i];
                for (int i = 0; i < m; ++i) v[i] -= dot * qk[i];
            }
        }
        double norm1 = 0.0;
        for (int i = 0; i < m; ++i) norm1 += v[i] * v[i];
        norm1 = sqrt(norm1);
        if (norm1 > 1e-9 * norm0) {
            double *qf = Q + (size_t)found * m;
            for (int i = 0; i < m; ++i) qf[i] = v[i] / norm1;
            B_out[found++] = col;
        }
    }

    free(Q);
    free(v);
    return (found == m) ? FX_OK : FX_ERR_SINGULAR;
}

/* Exact GMP Primal/Dual Simplex Polish starting from a valid basis B_idx (m cols).
 * Maintains exact rational tableau T (m x n) = A_B^{-1} A, rhs = A_B^{-1} b, rc = c - A^T y.
 * Uses Bland's rule to prevent cycling and guarantees exact certified optimality! */
static int lp_exact_simplex_polish_mpq(int m, int n,
                                       const mpq_t *A, const mpq_t *b, const mpq_t *c,
                                       int *B_idx, int max_pivots, int *pivots_done_out) {
    *pivots_done_out = 0;
    mpq_t *AB  = fx_mpq_alloc((size_t)m * (size_t)m);
    mpq_t *T   = fx_mpq_alloc((size_t)m * (size_t)n);
    mpq_t *rhs = fx_mpq_alloc((size_t)m);
    mpq_t *rc  = fx_mpq_alloc((size_t)n);
    mpq_t *col_in = fx_mpq_alloc((size_t)m);
    mpq_t *col_out = fx_mpq_alloc((size_t)m);
    uint8_t *in_B = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));

    for (int j = 0; j < m; ++j) {
        in_B[B_idx[j]] = 1;
        for (int i = 0; i < m; ++i) {
            mpq_set(AB[(size_t)i * m + j], A[(size_t)i * n + B_idx[j]]);
        }
    }

    /* Invert AB directly via Gauss-Jordan [AB | A | b] in exact GMP -> gives T and rhs! */
    int tot_cols = m + n + 1;
    mpq_t *aug = fx_mpq_alloc((size_t)m * (size_t)tot_cols);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) mpq_set(aug[(size_t)i * tot_cols + j], AB[(size_t)i * m + j]);
        for (int j = 0; j < n; ++j) mpq_set(aug[(size_t)i * tot_cols + m + j], A[(size_t)i * n + j]);
        mpq_set(aug[(size_t)i * tot_cols + m + n], b[i]);
    }

    mpq_t fac, prod, tmp, best_rat;
    mpq_init(fac); mpq_init(prod); mpq_init(tmp); mpq_init(best_rat);

    int status = FX_OK;
    for (int col = 0; col < m; ++col) {
        int piv = -1;
        for (int r = col; r < m; ++r) {
            if (mpq_sgn(aug[(size_t)r * tot_cols + col]) != 0) { piv = r; break; }
        }
        if (piv == -1) { status = FX_ERR_SINGULAR; break; }
        if (piv != col) {
            for (int j = col; j < tot_cols; ++j) {
                mpq_swap(aug[(size_t)col * tot_cols + j], aug[(size_t)piv * tot_cols + j]);
            }
        }
        mpq_set(tmp, aug[(size_t)col * tot_cols + col]);
        for (int j = col; j < tot_cols; ++j) {
            mpq_div(aug[(size_t)col * tot_cols + j], aug[(size_t)col * tot_cols + j], tmp);
        }
        for (int r = 0; r < m; ++r) {
            if (r == col || mpq_sgn(aug[(size_t)r * tot_cols + col]) == 0) continue;
            mpq_set(fac, aug[(size_t)r * tot_cols + col]);
            for (int j = col; j < tot_cols; ++j) {
                if (mpq_sgn(aug[(size_t)col * tot_cols + j]) != 0) {
                    mpq_mul(prod, fac, aug[(size_t)col * tot_cols + j]);
                    mpq_sub(aug[(size_t)r * tot_cols + j], aug[(size_t)r * tot_cols + j], prod);
                }
            }
        }
    }

    if (status == FX_OK) {
        for (int i = 0; i < m; ++i) {
            for (int j = 0; j < n; ++j) mpq_set(T[(size_t)i * n + j], aug[(size_t)i * tot_cols + m + j]);
            mpq_set(rhs[i], aug[(size_t)i * tot_cols + m + n]);
        }
        /* Reduced costs rc[j] = c[j] - sum_i c[B_idx[i]] * T[i, j] */
        for (int j = 0; j < n; ++j) {
            mpq_set(rc[j], c[j]);
            for (int i = 0; i < m; ++i) {
                if (mpq_sgn(c[B_idx[i]]) != 0 && mpq_sgn(T[(size_t)i * n + j]) != 0) {
                    mpq_mul(prod, c[B_idx[i]], T[(size_t)i * n + j]);
                    mpq_sub(rc[j], rc[j], prod);
                }
            }
        }

        int piv_cnt = 0;
        mpq_t *rc_p1 = fx_mpq_alloc((size_t)n);
        int bland_thresh = 2 * m + 20;
        while (piv_cnt < max_pivots) {
            /* Check primal feasibility and dual feasibility */
            int neg_p = -1, neg_d = -1;
            int use_bland = (piv_cnt >= bland_thresh);
            for (int i = 0; i < m; ++i) {
                if (mpq_sgn(rhs[i]) < 0) {
                    if (use_bland || neg_p == -1 || mpq_cmp(rhs[i], rhs[neg_p]) < 0) {
                        neg_p = i;
                        if (use_bland) break;
                    }
                }
            }
            for (int j = 0; j < n; ++j) {
                if (!in_B[j] && mpq_sgn(rc[j]) < 0) {
                    if (use_bland || neg_d == -1 || mpq_cmp(rc[j], rc[neg_d]) < 0) {
                        neg_d = j;
                        if (use_bland) break;
                    }
                }
            }
            if (neg_p == -1 && neg_d == -1) {
                status = FX_OK;
                break;
            }

            int p_row = -1, e_col = -1;
            if (neg_p == -1) {
                /* Primal feasible -> Exact Primal Simplex step (Dantzig -> Bland) */
                e_col = neg_d;
                int has_rat = 0;
                for (int i = 0; i < m; ++i) {
                    if (mpq_sgn(T[(size_t)i * n + e_col]) > 0) {
                        mpq_div(tmp, rhs[i], T[(size_t)i * n + e_col]);
                        if (!has_rat || mpq_cmp(tmp, best_rat) < 0 ||
                            (mpq_cmp(tmp, best_rat) == 0 && B_idx[i] < B_idx[p_row])) {
                            mpq_set(best_rat, tmp);
                            p_row = i;
                            has_rat = 1;
                        }
                    }
                }
                if (p_row == -1) { status = FX_ERR_UNBOUNDED; break; }
            } else if (neg_d == -1) {
                /* Dual feasible -> Exact Dual Simplex step */
                p_row = neg_p;
                int has_rat = 0;
                for (int j = 0; j < n; ++j) {
                    if (!in_B[j] && mpq_sgn(T[(size_t)p_row * n + j]) < 0) {
                        mpq_neg(prod, T[(size_t)p_row * n + j]);
                        mpq_div(tmp, rc[j], prod);
                        if (!has_rat || mpq_cmp(tmp, best_rat) < 0 ||
                            (mpq_cmp(tmp, best_rat) == 0 && j < e_col)) {
                            mpq_set(best_rat, tmp);
                            e_col = j;
                            has_rat = 1;
                        }
                    }
                }
                if (e_col == -1) { status = FX_ERR_INFEASIBLE; break; }
            } else {
                /* Exact GMP Phase-I Sum-of-Infeasibilities (SOI) Primal step!
                 * Exact derivative of SOI w.r.t. nonbasic x_j is g_j = sum_{i: rhs[i]<0} T[i, j]. */
                for (int j = 0; j < n; ++j) {
                    if (in_B[j]) continue;
                    mpq_set_ui(rc_p1[j], 0, 1);
                    for (int i = 0; i < m; ++i) {
                        if (mpq_sgn(rhs[i]) < 0 && mpq_sgn(T[(size_t)i * n + j]) != 0) {
                            mpq_add(rc_p1[j], rc_p1[j], T[(size_t)i * n + j]);
                        }
                    }
                    if (mpq_sgn(rc_p1[j]) < 0) {
                        if (use_bland || e_col == -1 || mpq_cmp(rc_p1[j], rc_p1[e_col]) < 0) {
                            e_col = j;
                            if (use_bland) break;
                        }
                    }
                }
                if (e_col == -1) { status = FX_ERR_INFEASIBLE; break; }

                /* Tightest feasible-row ceiling (never violates already-feasible rows!) */
                int has_feas = 0, feas_row = -1;
                for (int i = 0; i < m; ++i) {
                    if (mpq_sgn(rhs[i]) >= 0 && mpq_sgn(T[(size_t)i * n + e_col]) > 0) {
                        mpq_div(tmp, rhs[i], T[(size_t)i * n + e_col]);
                        if (!has_feas || mpq_cmp(tmp, best_rat) < 0 ||
                            (mpq_cmp(tmp, best_rat) == 0 && B_idx[i] < B_idx[feas_row])) {
                            mpq_set(best_rat, tmp);
                            feas_row = i;
                            has_feas = 1;
                        }
                    }
                }
                /* Also check infeasible rows becoming feasible within best_rat (pick largest step!) */
                int fix_row = -1;
                mpq_t best_fix;
                mpq_init(best_fix);
                for (int i = 0; i < m; ++i) {
                    if (mpq_sgn(rhs[i]) < 0 && mpq_sgn(T[(size_t)i * n + e_col]) < 0) {
                        mpq_div(tmp, rhs[i], T[(size_t)i * n + e_col]); /* > 0 */
                        if (!has_feas || mpq_cmp(tmp, best_rat) <= 0) {
                            if (fix_row == -1 || mpq_cmp(tmp, best_fix) > 0) {
                                mpq_set(best_fix, tmp);
                                fix_row = i;
                            }
                        }
                    }
                }
                mpq_clear(best_fix);
                p_row = (fix_row != -1) ? fix_row : feas_row;
                if (p_row == -1) { status = FX_ERR_NO_CONVERGE; break; }
            }

            /* Exact GMP tableau pivot on (p_row, e_col) */
            mpq_set(tmp, T[(size_t)p_row * n + e_col]);
            for (int j = 0; j < n; ++j) {
                mpq_div(T[(size_t)p_row * n + j], T[(size_t)p_row * n + j], tmp);
            }
            mpq_div(rhs[p_row], rhs[p_row], tmp);

            for (int i = 0; i < m; ++i) {
                if (i == p_row || mpq_sgn(T[(size_t)i * n + e_col]) == 0) continue;
                mpq_set(fac, T[(size_t)i * n + e_col]);
                for (int j = 0; j < n; ++j) {
                    if (mpq_sgn(T[(size_t)p_row * n + j]) != 0) {
                        mpq_mul(prod, fac, T[(size_t)p_row * n + j]);
                        mpq_sub(T[(size_t)i * n + j], T[(size_t)i * n + j], prod);
                    }
                }
                if (mpq_sgn(rhs[p_row]) != 0) {
                    mpq_mul(prod, fac, rhs[p_row]);
                    mpq_sub(rhs[i], rhs[i], prod);
                }
            }
            if (mpq_sgn(rc[e_col]) != 0) {
                mpq_set(fac, rc[e_col]);
                for (int j = 0; j < n; ++j) {
                    if (mpq_sgn(T[(size_t)p_row * n + j]) != 0) {
                        mpq_mul(prod, fac, T[(size_t)p_row * n + j]);
                        mpq_sub(rc[j], rc[j], prod);
                    }
                }
            }

            in_B[B_idx[p_row]] = 0;
            B_idx[p_row] = e_col;
            in_B[e_col] = 1;
            ++piv_cnt;
        }
        fx_mpq_free(rc_p1, (size_t)n);
        *pivots_done_out = piv_cnt;
        if (piv_cnt >= max_pivots) status = FX_ERR_STEP_LIMIT;
    }

    mpq_clear(fac); mpq_clear(prod); mpq_clear(tmp); mpq_clear(best_rat);
    fx_mpq_free(aug, (size_t)m * (size_t)tot_cols);
    fx_mpq_free(AB, (size_t)m * (size_t)m);
    fx_mpq_free(T, (size_t)m * (size_t)n);
    fx_mpq_free(rhs, (size_t)m);
    fx_mpq_free(rc, (size_t)n);
    fx_mpq_free(col_in, (size_t)m);
    fx_mpq_free(col_out, (size_t)m);
    free(in_B);
    return status;
}

/* ============================================================================
 * 4. Engine 2 Main Entry: Iterative Scale-Invariant Facial Peeling + Exact Polish
 * ========================================================================== */

int fx_solve_lp_mpq(int m, int n, const mpq_t *A, const mpq_t *b, const mpq_t *c,
                    int *B_out, mpq_t *x_out, mpq_t *y_out, mpq_t *s_out,
                    fx_lp_stats_t *stats) {
    double t_start = fx_now_ms();
    memset(stats, 0, sizeof(*stats));
    if (m <= 0 || n < m) return FX_ERR_INVALID_ARG;

    /* Lazy-GMP optimization: do NOT copy m x n mpq_t matrix A_cur until multi-scale peeling needed! */
    int mc = m, nc = n;
    int lazy_round1 = 1;
    mpq_t *A_cur = NULL;
    mpq_t *b_cur = NULL;
    mpq_t *c_cur = NULL;
    int   *col_gid = (int *)malloc((size_t)n * sizeof(int));
    int   *locked_B = (int *)malloc((size_t)m * sizeof(int));
    int    n_locked_B = 0;

    for (int j = 0; j < n; ++j) col_gid[j] = j;

    double *A_f = (double *)malloc((size_t)m * (size_t)n * sizeof(double));
    double *b_f = (double *)malloc((size_t)m * sizeof(double));
    double *c_f = (double *)malloc((size_t)n * sizeof(double));
    double *x_f = (double *)malloc((size_t)n * sizeof(double));
    double *y_f = (double *)malloc((size_t)m * sizeof(double));
    double *s_f = (double *)malloc((size_t)n * sizeof(double));
    fx_col_score_t *scores = (fx_col_score_t *)malloc((size_t)n * sizeof(fx_col_score_t));
    int *order = (int *)malloc((size_t)n * sizeof(int));

    mpq_t b_scale, c_scale, fac, prod, piv_val;
    mpq_init(b_scale); mpq_init(c_scale); mpq_init(fac); mpq_init(prod); mpq_init(piv_val);

    int certified = 0;
    int max_rounds = 2 * m + 20;

    for (int rd = 1; rd <= max_rounds && mc > 0 && nc >= mc; ++rd) {
        stats->rounds++;

        const mpq_t *A_ref = lazy_round1 ? A : A_cur;
        const mpq_t *b_ref = lazy_round1 ? b : b_cur;
        const mpq_t *c_ref = lazy_round1 ? c : c_cur;

        /* Exact GMP scale normalization of b_ref and c_ref -> unit float64! */
        double te0 = fx_now_ms();
        int b_nz = fx_mpq_vec_normalize_f64(mc, b_ref, b_f, b_scale);
        int c_nz = fx_mpq_vec_normalize_f64(nc, c_ref, c_f, c_scale);
        /* Row-normalize A_f alongside b_f for numerical stability in the float64 probe */
        for (int i = 0; i < mc; ++i) {
            double rmax = 0.0;
            for (int j = 0; j < nc; ++j) {
                double v = (mpq_sgn(A_ref[(size_t)i * nc + j]) != 0) ? mpq_get_d(A_ref[(size_t)i * nc + j]) : 0.0;
                A_f[(size_t)i * nc + j] = v;
                if (fabs(v) > rmax) rmax = fabs(v);
            }
            if (rmax > 1e-12) {
                double inv_rm = 1.0 / rmax;
                for (int j = 0; j < nc; ++j) A_f[(size_t)i * nc + j] *= inv_rm;
                b_f[i] *= inv_rm;
            }
        }
        stats->exact_ms += (fx_now_ms() - te0);

        /* If b_ref == 0 and c_ref >= 0: remaining variables are 0 (degenerate tail)! */
        if (!b_nz) {
            int all_c_nn = 1;
            for (int j = 0; j < nc; ++j) {
                if (mpq_sgn(c_ref[j]) < 0) { all_c_nn = 0; break; }
            }
            if (all_c_nn) break;
        }
        (void)c_nz;

        /* Fast sparse AVX2 float64 Mehrotra primal-dual IPM probe */
        double ti0 = fx_now_ms();
        int iters = 0;
        lp_ipm_probe_f64(mc, nc, A_f, b_f, c_f, 1e-10, 120, x_f, y_f, s_f, &iters);
        stats->ipm_ms += (fx_now_ms() - ti0);
        stats->total_ipm_iters += iters;

        /* Rank active columns by Tapia-style primal-dual ratio x_j / (x_j + s_j) */
        for (int j = 0; j < nc; ++j) {
            scores[j].idx = j;
            scores[j].score = x_f[j] / (x_f[j] + s_f[j] + 1e-30);
        }
        qsort(scores, (size_t)nc, sizeof(fx_col_score_t), cmp_col_score_desc);
        for (int j = 0; j < nc; ++j) order[j] = scores[j].idx;

        /* FAST-PATH CHECK: assemble full candidate basis (locked_B + top mc active cols)
         * and immediately test exact Dixon/GMP optimality on the ORIGINAL (A, b, c)! */
        int *cand_sub = (int *)malloc((size_t)mc * sizeof(int));
        if (select_independent_basis_f64(mc, nc, A_f, order, cand_sub) == FX_OK) {
            for (int k = 0; k < n_locked_B; ++k) B_out[k] = locked_B[k];
            for (int k = 0; k < mc; ++k) B_out[n_locked_B + k] = col_gid[cand_sub[k]];

            double tv0 = fx_now_ms();
            int pok = 0, dok = 0;
            int rc = fx_lp_eval_basis_mpq(m, n, A, b, c, B_out, x_out, y_out, s_out, &pok, &dok);
            stats->exact_ms += (fx_now_ms() - tv0);
            if (rc == FX_OK && pok && dok) {
                certified = 1;
                free(cand_sub);
                break;
            }
            /* Degenerate-face fast polish: if basis is ALREADY primal-feasible or dual-feasible
             * in exact GMP (typical on degenerate Netlib LPs where IPM hits analytic center),
             * run exact Bland primal/dual simplex polish directly from B_out! */
            if (rc == FX_OK && (pok || dok)) {
                double tp0 = fx_now_ms();
                int pivs = 0;
                int rc_p = lp_exact_simplex_polish_mpq(m, n, A, b, c, B_out, 4 * m + 40, &pivs);
                stats->cleanup_steps += pivs;
                if (rc_p == FX_OK) {
                    int pok2 = 0, dok2 = 0;
                    if (fx_lp_eval_basis_mpq(m, n, A, b, c, B_out, x_out, y_out, s_out, &pok2, &dok2) == FX_OK &&
                        pok2 && dok2) {
                        stats->exact_ms += (fx_now_ms() - tp0);
                        certified = 1;
                        free(cand_sub);
                        break;
                    }
                }
                stats->exact_ms += (fx_now_ms() - tp0);
            }
        }
        free(cand_sub);

        /* Materialize exact GMP (A_cur, b_cur, c_cur) now that multi-scale peeling is required! */
        double ts0 = fx_now_ms();
        if (lazy_round1) {
            A_cur = fx_mpq_alloc((size_t)m * (size_t)n);
            b_cur = fx_mpq_alloc((size_t)m);
            c_cur = fx_mpq_alloc((size_t)n);
            for (size_t i = 0; i < (size_t)m * (size_t)n; ++i) mpq_set(A_cur[i], A[i]);
            for (int i = 0; i < m; ++i) mpq_set(b_cur[i], b[i]);
            for (int j = 0; j < n; ++j) mpq_set(c_cur[j], c[j]);
            lazy_round1 = 0;
        }

        /* ITERATIVE SCALE-INVARIANT PRIMAL FACIAL PEELING (v2.0):
         * Lock the dominant primal variable (x_f >= 0.1*max_x, s_f <= 1e-2*x_f), exact-pivot,
         * and re-normalize b_cur/c_cur so every scale layer down to 10^-200 emerges cleanly! */
        double max_x = 0.0;
        for (int j = 0; j < nc; ++j) if (x_f[j] > max_x) max_x = x_f[j];
        double tau_x = fmax(1e-3, 0.1 * max_x);

        int peel_gids[2];
        int peel_is_dual[2];
        int n_peel = 0;

        for (int t = 0; t < nc; ++t) {
            int j_loc = order[t];
            if (x_f[j_loc] < tau_x) break;
            if (s_f[j_loc] <= 1e-2 * x_f[j_loc]) {
                peel_gids[0] = col_gid[j_loc];
                peel_is_dual[0] = 0;
                n_peel = 1;
                break;
            }
        }

        int peeled_any = 0;
        for (int pk = 0; pk < n_peel && mc > 0; ++pk) {
            int j_loc = -1;
            for (int j = 0; j < nc; ++j) if (col_gid[j] == peel_gids[pk]) { j_loc = j; break; }
            if (j_loc == -1) continue;

            /* Find best nonzero pivot row p in column j_loc of exact A_cur */
            int p_row = -1;
            double best_piv_score = -1.0;
            for (int i = 0; i < mc; ++i) {
                if (mpq_sgn(A_cur[(size_t)i * nc + j_loc]) != 0) {
                    double av = fabs(mpq_get_d(A_cur[(size_t)i * nc + j_loc]));
                    double sc = peel_is_dual[pk] ? (av * (1.0 + fabs(y_f[i]))) : av;
                    if (p_row == -1 || sc > best_piv_score) {
                        best_piv_score = sc;
                        p_row = i;
                    }
                }
            }
            if (p_row == -1) continue;

            /* Exact GMP Gauss-Jordan pivot on (p_row, j_loc) and delete row p_row & col j_loc! */
            locked_B[n_locked_B++] = col_gid[j_loc];
            mpq_set(piv_val, A_cur[(size_t)p_row * nc + j_loc]);

            /* Normalize pivot row */
            for (int j = 0; j < nc; ++j) {
                if (mpq_sgn(A_cur[(size_t)p_row * nc + j]) != 0) {
                    mpq_div(A_cur[(size_t)p_row * nc + j], A_cur[(size_t)p_row * nc + j], piv_val);
                }
            }
            if (mpq_sgn(b_cur[p_row]) != 0) {
                mpq_div(b_cur[p_row], b_cur[p_row], piv_val);
            }

            /* Eliminate column j_loc from all other rows i != p_row */
            for (int i = 0; i < mc; ++i) {
                if (i == p_row || mpq_sgn(A_cur[(size_t)i * nc + j_loc]) == 0) continue;
                mpq_set(fac, A_cur[(size_t)i * nc + j_loc]);
                for (int j = 0; j < nc; ++j) {
                    if (mpq_sgn(A_cur[(size_t)p_row * nc + j]) != 0) {
                        mpq_mul(prod, fac, A_cur[(size_t)p_row * nc + j]);
                        mpq_sub(A_cur[(size_t)i * nc + j], A_cur[(size_t)i * nc + j], prod);
                    }
                }
                if (mpq_sgn(b_cur[p_row]) != 0) {
                    mpq_mul(prod, fac, b_cur[p_row]);
                    mpq_sub(b_cur[i], b_cur[i], prod);
                }
            }

            /* Reduce objective c_cur: c_k <- c_k - c_{j_loc} * A_{p_row, k} */
            if (mpq_sgn(c_cur[j_loc]) != 0) {
                mpq_set(fac, c_cur[j_loc]);
                for (int j = 0; j < nc; ++j) {
                    if (mpq_sgn(A_cur[(size_t)p_row * nc + j]) != 0) {
                        mpq_mul(prod, fac, A_cur[(size_t)p_row * nc + j]);
                        mpq_sub(c_cur[j], c_cur[j], prod);
                    }
                }
            }

            /* Compact (A_cur, b_cur, c_cur, col_gid) by deleting row p_row and col j_loc */
            int mn = mc - 1, nn = nc - 1;
            mpq_t *A_next = (mn > 0 && nn > 0) ? fx_mpq_alloc((size_t)mn * (size_t)nn) : NULL;
            mpq_t *b_next = (mn > 0) ? fx_mpq_alloc((size_t)mn) : NULL;
            mpq_t *c_next = (nn > 0) ? fx_mpq_alloc((size_t)nn) : NULL;

            int ri = 0;
            for (int i = 0; i < mc; ++i) {
                if (i == p_row) continue;
                mpq_set(b_next[ri], b_cur[i]);
                y_f[ri] = y_f[i];
                int rj = 0;
                for (int j = 0; j < nc; ++j) {
                    if (j == j_loc) continue;
                    mpq_set(A_next[(size_t)ri * nn + rj], A_cur[(size_t)i * nc + j]);
                    ++rj;
                }
                ++ri;
            }
            int rj = 0;
            for (int j = 0; j < nc; ++j) {
                if (j == j_loc) continue;
                mpq_set(c_next[rj], c_cur[j]);
                col_gid[rj] = col_gid[j];
                ++rj;
            }

            fx_mpq_free(A_cur, (size_t)mc * (size_t)nc);
            fx_mpq_free(b_cur, (size_t)mc);
            fx_mpq_free(c_cur, (size_t)nc);
            A_cur = A_next;
            b_cur = b_next;
            c_cur = c_next;
            mc = mn;
            nc = nn;
            peeled_any = 1;
        }
        stats->exact_ms += (fx_now_ms() - ts0);

        if (!peeled_any) break;
    }

    /* If facial peeling completed mc == 0, test locked_B directly on ORIGINAL (A, b, c) */
    if (!certified && n_locked_B == m) {
        double tv0 = fx_now_ms();
        int pok = 0, dok = 0;
        memcpy(B_out, locked_B, (size_t)m * sizeof(int));
        int rc = fx_lp_eval_basis_mpq(m, n, A, b, c, B_out, x_out, y_out, s_out, &pok, &dok);
        stats->exact_ms += (fx_now_ms() - tv0);
        if (rc == FX_OK && pok && dok) certified = 1;
    }

    /* Stage 3: Exact GMP Primal/Dual Simplex Polish from best basis (handles residual ties/degeneracy!) */
    if (!certified) {
        double tp0 = fx_now_ms();
        /* Build a guaranteed nonsingular starting basis prioritizing locked_B */
        uint8_t *used = (uint8_t *)calloc((size_t)n, sizeof(uint8_t));
        int pos = 0;
        for (int k = 0; k < n_locked_B && pos < n; ++k) {
            if (!used[locked_B[k]]) { order[pos++] = locked_B[k]; used[locked_B[k]] = 1; }
        }
        for (int j = 0; j < n; ++j) {
            if (!used[j]) { order[pos++] = j; used[j] = 1; }
        }
        free(used);

        /* Convert original A to float64 for fast independent completion */
        for (int i = 0; i < m; ++i) {
            double rmax = 0.0;
            for (int j = 0; j < n; ++j) {
                double v = mpq_get_d(A[(size_t)i * n + j]);
                A_f[(size_t)i * n + j] = v;
                if (fabs(v) > rmax) rmax = fabs(v);
            }
            if (rmax > 1e-12) {
                for (int j = 0; j < n; ++j) A_f[(size_t)i * n + j] /= rmax;
            }
        }
        if (select_independent_basis_f64(m, n, A_f, order, B_out) == FX_OK) {
            int pivs = 0;
            int rc = lp_exact_simplex_polish_mpq(m, n, A, b, c, B_out, 4 * m + 40, &pivs);
            stats->cleanup_steps = pivs;
            if (rc == FX_OK) {
                int pok = 0, dok = 0;
                if (fx_lp_eval_basis_mpq(m, n, A, b, c, B_out, x_out, y_out, s_out, &pok, &dok) == FX_OK &&
                    pok && dok) {
                    certified = 1;
                }
            }
        }
        stats->exact_ms += (fx_now_ms() - tp0);
    }

    mpq_clear(b_scale); mpq_clear(c_scale); mpq_clear(fac); mpq_clear(prod); mpq_clear(piv_val);
    if (A_cur) fx_mpq_free(A_cur, (size_t)mc * (size_t)nc);
    if (b_cur) fx_mpq_free(b_cur, (size_t)mc);
    if (c_cur) fx_mpq_free(c_cur, (size_t)nc);
    free(col_gid); free(locked_B);
    free(A_f); free(b_f); free(c_f); free(x_f); free(y_f); free(s_f);
    free(scores); free(order);

    stats->certified_exact = certified;
    stats->status = certified ? FX_OK : FX_ERR_NO_CONVERGE;
    stats->elapsed_ms = fx_now_ms() - t_start;
    return stats->status;
}

FX_API int fx_solve_lp_str(int m, int n,
                           const char *const *A_str,
                           const char *const *b_str,
                           const char *const *c_str,
                           int *B_out, char **x_str_out, char **y_str_out,
                           char **obj_str_out, fx_lp_stats_t *stats) {
    mpq_t *A = fx_mpq_alloc((size_t)m * (size_t)n);
    mpq_t *b = fx_mpq_alloc((size_t)m);
    mpq_t *c = fx_mpq_alloc((size_t)n);
    mpq_t *x = fx_mpq_alloc((size_t)n);
    mpq_t *y = fx_mpq_alloc((size_t)m);
    mpq_t *s = fx_mpq_alloc((size_t)n);

    for (size_t i = 0; i < (size_t)m * (size_t)n; ++i) {
        if (fx_mpq_set_from_str(A[i], A_str[i]) != FX_OK) goto bad_arg;
    }
    for (int i = 0; i < m; ++i) {
        if (fx_mpq_set_from_str(b[i], b_str[i]) != FX_OK) goto bad_arg;
    }
    for (int j = 0; j < n; ++j) {
        if (fx_mpq_set_from_str(c[j], c_str[j]) != FX_OK) goto bad_arg;
    }

    int rc = fx_solve_lp_mpq(m, n, A, b, c, B_out, x, y, s, stats);
    if (rc == FX_OK) {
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

    fx_mpq_free(A, (size_t)m * (size_t)n);
    fx_mpq_free(b, (size_t)m);
    fx_mpq_free(c, (size_t)n);
    fx_mpq_free(x, (size_t)n);
    fx_mpq_free(y, (size_t)m);
    fx_mpq_free(s, (size_t)n);
    return rc;

bad_arg:
    fx_mpq_free(A, (size_t)m * (size_t)n);
    fx_mpq_free(b, (size_t)m);
    fx_mpq_free(c, (size_t)n);
    fx_mpq_free(x, (size_t)n);
    fx_mpq_free(y, (size_t)m);
    fx_mpq_free(s, (size_t)n);
    return FX_ERR_INVALID_ARG;
}
