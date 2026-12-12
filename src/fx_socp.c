/*
 * FacetEx v3.0 — Exact Facial-Reduction Second-Order Cone Programming Engine
 *
 * Solves and certifies standard-form SOCPs in exact rational arithmetic (Q):
 *   min  c^T x
 *   s.t. A x = b
 *        x in K = R_+^{n_lin} x Q_{k_0} x ... x Q_{k_{r-1}}
 *   where Q_k = { (t, u) in R x R^{k-1} : t >= ||u||_2 }.
 *
 * Three-Pillar Architecture:
 *   1. Iterative Exact Rational Lorentz-Cone Facial Reduction (FR):
 *      - Detects exposing vectors v with A^T v in K \ {0} and b^T v <= 0
 *      - Immediate exact conic Farkas infeasibility if b^T v < 0
 *      - Peels zero faces (interior exposing vector) & collapses extreme rays
 *        Q_k -> R_+ along exact square-root-free rational rays (1, -z_u/z_0)
 *      - Prunes zero / linearly-dependent rows (or certifies infeasibility)
 *      - Exact backward primal & dual lifting preserves b^T y identically!
 *   2. Native C11 Homogeneous Self-Dual (HSD) Nesterov-Todd Mehrotra IPM:
 *      - Exact Jordan algebra & rank-1 NT scaling in sparse symmetric KKT form
 *      - Dense partial-pivoting LU (N <= 320) or Markowitz sparse LU (N > 320)
 *        with iterative refinement
 *      - Multi-level interior central-path checkpointing for exact projection
 *      - Automatic detection of primal/dual infeasibility & Slater stalls
 *   3. Exact Rational GMP Quadratic Cone Certification:
 *      - Interior-prioritized column basis selection + 61-bit M61 Sparse Dixon
 *        exact rational affine projection (Ax == b with ZERO error in Q!)
 *      - Exact dual slack s = c - A^T y (A^T y + s == c with ZERO error in Q!)
 *      - Exact quadratic cone checks t_q >= 0, t_q^2 >= ||u_q||^2 in Q (NO sqrt!)
 *      - Rigorous exact duality gap bound (c^T x - b^T y) / (1 + |c^T x|) <= tol
 */

#ifndef FACETEX_BUILD_DLL
#define FACETEX_BUILD_DLL
#endif

#include "facetex.h"
#include "fx_sparse_internal.h"

#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <math.h>

/* ============================================================================
 * 1. Exact Sparse SOCP Problem Container & Cone Primitives
 * ========================================================================== */

typedef struct {
    int     m;
    int     n;
    int     n_lin;
    int     n_cones;
    int    *cone_dims;
    int    *cone_off;     /* length n_cones; cone_off[0] = n_lin */

    int     nnz;
    int    *cptr;         /* CSC column pointers, length n+1 */
    int    *ridx;         /* CSC row indices, length nnz */
    mpq_t  *val_q;        /* CSC exact values, length nnz */
    double *val_d;        /* CSC float64 values, length nnz */

    mpq_t  *b_q;          /* length m */
    mpq_t  *c_q;          /* length n */
    double *b_d;          /* length m */
    double *c_d;          /* length n */

    int    *orig_row_map; /* maps row i -> original problem row index */
} fx_socp_prob_t;

static void fx_socp_prob_free(fx_socp_prob_t *P) {
    if (!P) return;
    free(P->cone_dims);
    free(P->cone_off);
    free(P->cptr);
    free(P->ridx);
    if (P->val_q) fx_mpq_free(P->val_q, (size_t)P->nnz);
    free(P->val_d);
    if (P->b_q) fx_mpq_free(P->b_q, (size_t)P->m);
    if (P->c_q) fx_mpq_free(P->c_q, (size_t)P->n);
    free(P->b_d);
    free(P->c_d);
    free(P->orig_row_map);
    memset(P, 0, sizeof(*P));
}

static void fx_socp_build_cone_off(fx_socp_prob_t *P) {
    P->cone_off = (int *)malloc((size_t)(P->n_cones > 0 ? P->n_cones : 1) * sizeof(int));
    int off = P->n_lin;
    for (int q = 0; q < P->n_cones; ++q) {
        P->cone_off[q] = off;
        off += P->cone_dims[q];
    }
}

static void fx_socp_sync_f64(fx_socp_prob_t *P) {
    free(P->val_d);
    free(P->b_d);
    free(P->c_d);
    P->val_d = (double *)malloc((size_t)(P->nnz > 0 ? P->nnz : 1) * sizeof(double));
    P->b_d   = (double *)malloc((size_t)(P->m > 0 ? P->m : 1) * sizeof(double));
    P->c_d   = (double *)malloc((size_t)(P->n > 0 ? P->n : 1) * sizeof(double));
    for (int k = 0; k < P->nnz; ++k) P->val_d[k] = mpq_get_d(P->val_q[k]);
    for (int i = 0; i < P->m; ++i)   P->b_d[i]   = mpq_get_d(P->b_q[i]);
    for (int j = 0; j < P->n; ++j)   P->c_d[j]   = mpq_get_d(P->c_q[j]);
}

/* Classify a vector v[0..k-1] wrt Lorentz cone Q_k in exact mpq_t:
 *  -1: not in Q_k
 *   0: identically zero
 *   1: nonzero on boundary (v0 > 0 and v0^2 == ||v_u||^2)
 *   2: strictly interior   (v0 > 0 and v0^2 >  ||v_u||^2)
 */
static int fx_lorentz_classify_mpq(int k, const mpq_t *v) {
    int s0 = mpq_sgn(v[0]);
    if (s0 < 0) return -1;
    mpq_t lhs, rhs, tmp;
    mpq_init(lhs); mpq_init(rhs); mpq_init(tmp);
    mpq_mul(lhs, v[0], v[0]);
    mpq_set_ui(rhs, 0, 1);
    for (int t = 1; t < k; ++t) {
        if (mpq_sgn(v[t]) != 0) {
            mpq_mul(tmp, v[t], v[t]);
            mpq_add(rhs, rhs, tmp);
        }
    }
    int res;
    if (s0 == 0) {
        res = (mpq_sgn(rhs) == 0) ? 0 : -1;
    } else {
        int cmp = mpq_cmp(lhs, rhs);
        if (cmp < 0) res = -1;
        else if (cmp == 0) res = 1;
        else res = 2;
    }
    mpq_clear(lhs); mpq_clear(rhs); mpq_clear(tmp);
    return res;
}

/* Check exact v in K. Returns 1 if v in K, 0 otherwise.
 * *is_nonzero_out = 1 iff v != 0. *is_strict_out = 1 iff v in int(K). */
static int fx_socp_in_cone_mpq(const fx_socp_prob_t *P, const mpq_t *v,
                               int *is_nonzero_out, int *is_strict_out) {
    int nz = 0;
    int strict = 1;
    for (int j = 0; j < P->n_lin; ++j) {
        int s = mpq_sgn(v[j]);
        if (s < 0) return 0;
        if (s > 0) nz = 1;
        else strict = 0;
    }
    for (int q = 0; q < P->n_cones; ++q) {
        int c = fx_lorentz_classify_mpq(P->cone_dims[q], v + P->cone_off[q]);
        if (c < 0) return 0;
        if (c > 0) nz = 1;
        if (c < 2) strict = 0;
    }
    if (is_nonzero_out) *is_nonzero_out = nz;
    if (is_strict_out)  *is_strict_out  = strict;
    return 1;
}

/* Exact sparse matvec: y = A * x (length m) */
static void fx_socp_Ax_mpq(const fx_socp_prob_t *P, const mpq_t *x, mpq_t *y) {
    mpq_t prod;
    mpq_init(prod);
    for (int i = 0; i < P->m; ++i) mpq_set_ui(y[i], 0, 1);
    for (int j = 0; j < P->n; ++j) {
        if (mpq_sgn(x[j]) == 0) continue;
        for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
            mpq_mul(prod, P->val_q[p], x[j]);
            mpq_add(y[P->ridx[p]], y[P->ridx[p]], prod);
        }
    }
    mpq_clear(prod);
}

/* Exact sparse transpose matvec: z = A^T * y (length n) */
static void fx_socp_ATy_mpq(const fx_socp_prob_t *P, const mpq_t *y, mpq_t *z) {
    mpq_t prod;
    mpq_init(prod);
    for (int j = 0; j < P->n; ++j) {
        mpq_set_ui(z[j], 0, 1);
        for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
            int i = P->ridx[p];
            if (mpq_sgn(y[i]) == 0) continue;
            mpq_mul(prod, P->val_q[p], y[i]);
            mpq_add(z[j], z[j], prod);
        }
    }
    mpq_clear(prod);
}

/* Exact dot product */
static void fx_mpq_dot(int n, const mpq_t *a, const mpq_t *b, mpq_t out) {
    mpq_t prod;
    mpq_init(prod);
    mpq_set_ui(out, 0, 1);
    for (int i = 0; i < n; ++i) {
        if (mpq_sgn(a[i]) == 0 || mpq_sgn(b[i]) == 0) continue;
        mpq_mul(prod, a[i], b[i]);
        mpq_add(out, out, prod);
    }
    mpq_clear(prod);
}

/* Continued-fraction clean rational approximation for exposing vectors & Farkas rays */
static void fx_double_to_clean_mpq(double val, double rel_tol, int64_t max_den, mpq_t out) {
    if (!isfinite(val) || fabs(val) < 1e-11) {
        mpq_set_ui(out, 0, 1);
        return;
    }
    int neg = (val < 0.0);
    double x = neg ? -val : val;
    double abs_tol = rel_tol * (1.0 + x);
    if (x > 1e14) {
        mpq_set_d(out, val);
        return;
    }
    int64_t p0 = 0, q0 = 1;
    int64_t p1 = 1, q1 = 0;
    double rem = x;
    for (int iter = 0; iter < 40; ++iter) {
        int64_t a = (int64_t)floor(rem);
        if (a > 0 && q1 > 0 && a > (max_den - q0) / q1) {
            int64_t a_lim = (max_den - q0) / q1;
            if (a_lim >= 1) {
                int64_t p2 = a_lim * p1 + p0;
                int64_t q2 = a_lim * q1 + q0;
                double err1 = fabs(x - (double)p1 / (double)q1);
                double err2 = fabs(x - (double)p2 / (double)q2);
                if (err2 < err1) { p1 = p2; q1 = q2; }
            }
            break;
        }
        int64_t p2 = a * p1 + p0;
        int64_t q2 = a * q1 + q0;
        if (q2 > max_den) break;
        p0 = p1; q0 = q1;
        p1 = p2; q1 = q2;
        double approx = (double)p1 / (double)q1;
        if (fabs(x - approx) <= abs_tol) break;
        double frac = rem - (double)a;
        if (frac < 1e-13) break;
        rem = 1.0 / frac;
    }
    if (q1 <= 0) {
        mpq_set_d(out, val);
        return;
    }
    mpz_t num, den;
    mpz_init(num); mpz_init(den);
    mpz_set_si(num, neg ? -p1 : p1);
    mpz_set_si(den, q1);
    mpq_set_num(out, num);
    mpq_set_den(out, den);
    mpq_canonicalize(out);
    mpz_clear(num); mpz_clear(den);
}

/* Build a clean CSC fx_socp_prob_t from COO string inputs */
static int fx_socp_build_from_coo(
    int m, int n, int n_lin, int n_cones, const int *cone_dims,
    int a_nnz, const int *a_row, const int *a_col, const char *const *a_val_str,
    const char *const *b_str, const char *const *c_str,
    fx_socp_prob_t *P)
{
    memset(P, 0, sizeof(*P));
    if (m < 0 || n <= 0 || n_lin < 0 || n_cones < 0) return FX_ERR_INVALID_ARG;
    int sum_dim = n_lin;
    for (int q = 0; q < n_cones; ++q) {
        if (!cone_dims || cone_dims[q] < 2) return FX_ERR_INVALID_ARG;
        sum_dim += cone_dims[q];
    }
    if (sum_dim != n) return FX_ERR_INVALID_ARG;

    P->m = m;
    P->n = n;
    P->n_lin = n_lin;
    P->n_cones = n_cones;
    P->cone_dims = (int *)malloc((size_t)(n_cones > 0 ? n_cones : 1) * sizeof(int));
    for (int q = 0; q < n_cones; ++q) P->cone_dims[q] = cone_dims[q];
    fx_socp_build_cone_off(P);

    P->b_q = fx_mpq_alloc((size_t)(m > 0 ? m : 1));
    P->c_q = fx_mpq_alloc((size_t)n);
    P->orig_row_map = (int *)malloc((size_t)(m > 0 ? m : 1) * sizeof(int));
    for (int i = 0; i < m; ++i) {
        P->orig_row_map[i] = i;
        if (!b_str || !b_str[i] || fx_mpq_set_from_str(P->b_q[i], b_str[i]) != 0) {
            fx_socp_prob_free(P);
            return FX_ERR_INVALID_ARG;
        }
    }
    for (int j = 0; j < n; ++j) {
        if (!c_str || !c_str[j] || fx_mpq_set_from_str(P->c_q[j], c_str[j]) != 0) {
            fx_socp_prob_free(P);
            return FX_ERR_INVALID_ARG;
        }
    }

    /* Count COO per column, summing duplicates cleanly */
    int *cnt = (int *)calloc((size_t)(n + 1), sizeof(int));
    for (int k = 0; k < a_nnz; ++k) {
        int r = a_row[k], col = a_col[k];
        if (r < 0 || r >= m || col < 0 || col >= n) {
            free(cnt); fx_socp_prob_free(P); return FX_ERR_INVALID_ARG;
        }
        cnt[col]++;
    }
    int *raw_ptr = (int *)malloc((size_t)(n + 1) * sizeof(int));
    raw_ptr[0] = 0;
    for (int j = 0; j < n; ++j) raw_ptr[j + 1] = raw_ptr[j] + cnt[j];
    int *raw_ridx = (int *)malloc((size_t)(a_nnz > 0 ? a_nnz : 1) * sizeof(int));
    mpq_t *raw_val = fx_mpq_alloc((size_t)(a_nnz > 0 ? a_nnz : 1));
    int *cur = (int *)malloc((size_t)n * sizeof(int));
    memcpy(cur, raw_ptr, (size_t)n * sizeof(int));

    for (int k = 0; k < a_nnz; ++k) {
        int col = a_col[k];
        int pos = cur[col]++;
        raw_ridx[pos] = a_row[k];
        if (!a_val_str || !a_val_str[k] || fx_mpq_set_from_str(raw_val[pos], a_val_str[k]) != 0) {
            free(cnt); free(raw_ptr); free(raw_ridx); free(cur);
            fx_mpq_free(raw_val, (size_t)(a_nnz > 0 ? a_nnz : 1));
            fx_socp_prob_free(P);
            return FX_ERR_INVALID_ARG;
        }
    }

    /* Deduplicate & strip exact zeros per column */
    int *mark = (int *)malloc((size_t)(m > 0 ? m : 1) * sizeof(int));
    for (int i = 0; i < m; ++i) mark[i] = -1;

    P->cptr = (int *)malloc((size_t)(n + 1) * sizeof(int));
    int *tmp_ridx = (int *)malloc((size_t)(a_nnz > 0 ? a_nnz : 1) * sizeof(int));
    mpq_t *tmp_val = fx_mpq_alloc((size_t)(a_nnz > 0 ? a_nnz : 1));
    int nnz_out = 0;
    P->cptr[0] = 0;

    for (int j = 0; j < n; ++j) {
        int col_start = nnz_out;
        for (int p = raw_ptr[j]; p < raw_ptr[j + 1]; ++p) {
            if (mpq_sgn(raw_val[p]) == 0) continue;
            int r = raw_ridx[p];
            if (mark[r] >= col_start) {
                mpq_add(tmp_val[mark[r]], tmp_val[mark[r]], raw_val[p]);
            } else {
                mark[r] = nnz_out;
                tmp_ridx[nnz_out] = r;
                mpq_set(tmp_val[nnz_out], raw_val[p]);
                nnz_out++;
            }
        }
        /* Compact exact zeros created by duplicate cancellation & reset mark */
        int write_pos = col_start;
        for (int p = col_start; p < nnz_out; ++p) {
            int r = tmp_ridx[p];
            mark[r] = -1;
            if (mpq_sgn(tmp_val[p]) != 0) {
                if (write_pos != p) {
                    tmp_ridx[write_pos] = r;
                    mpq_set(tmp_val[write_pos], tmp_val[p]);
                }
                write_pos++;
            }
        }
        nnz_out = write_pos;
        P->cptr[j + 1] = nnz_out;
    }

    P->nnz = nnz_out;
    P->ridx = (int *)malloc((size_t)(nnz_out > 0 ? nnz_out : 1) * sizeof(int));
    P->val_q = fx_mpq_alloc((size_t)(nnz_out > 0 ? nnz_out : 1));
    for (int k = 0; k < nnz_out; ++k) {
        P->ridx[k] = tmp_ridx[k];
        mpq_set(P->val_q[k], tmp_val[k]);
    }

    free(cnt); free(raw_ptr); free(raw_ridx); free(cur); free(mark); free(tmp_ridx);
    fx_mpq_free(raw_val, (size_t)(a_nnz > 0 ? a_nnz : 1));
    fx_mpq_free(tmp_val, (size_t)(a_nnz > 0 ? a_nnz : 1));

    fx_socp_sync_f64(P);
    return FX_OK;
}

static void fx_socp_prob_copy(const fx_socp_prob_t *src, fx_socp_prob_t *dst) {
    memset(dst, 0, sizeof(*dst));
    dst->m = src->m; dst->n = src->n;
    dst->n_lin = src->n_lin; dst->n_cones = src->n_cones;
    dst->nnz = src->nnz;
    dst->cone_dims = (int *)malloc((size_t)(src->n_cones > 0 ? src->n_cones : 1) * sizeof(int));
    if (src->n_cones > 0) memcpy(dst->cone_dims, src->cone_dims, (size_t)src->n_cones * sizeof(int));
    fx_socp_build_cone_off(dst);

    dst->cptr = (int *)malloc((size_t)(src->n + 1) * sizeof(int));
    memcpy(dst->cptr, src->cptr, (size_t)(src->n + 1) * sizeof(int));
    dst->ridx = (int *)malloc((size_t)(src->nnz > 0 ? src->nnz : 1) * sizeof(int));
    if (src->nnz > 0) memcpy(dst->ridx, src->ridx, (size_t)src->nnz * sizeof(int));
    dst->val_q = fx_mpq_alloc((size_t)(src->nnz > 0 ? src->nnz : 1));
    for (int k = 0; k < src->nnz; ++k) mpq_set(dst->val_q[k], src->val_q[k]);

    dst->b_q = fx_mpq_alloc((size_t)(src->m > 0 ? src->m : 1));
    for (int i = 0; i < src->m; ++i) mpq_set(dst->b_q[i], src->b_q[i]);
    dst->c_q = fx_mpq_alloc((size_t)(src->n > 0 ? src->n : 1));
    for (int j = 0; j < src->n; ++j) mpq_set(dst->c_q[j], src->c_q[j]);

    dst->orig_row_map = (int *)malloc((size_t)(src->m > 0 ? src->m : 1) * sizeof(int));
    if (src->m > 0) memcpy(dst->orig_row_map, src->orig_row_map, (size_t)src->m * sizeof(int));
    fx_socp_sync_f64(dst);
}

/* ============================================================================
 * 2. Exact Facial Reduction Chain & Row-Rank Pruning
 * ========================================================================== */

typedef struct {
    int     is_row_prune;     /* 0 = cone FR step, 1 = row-drop step */
    fx_socp_prob_t P_before;  /* snapshot of problem before this step */

    /* Used when is_row_prune == 0 (cone FR step): */
    mpq_t  *v_step;           /* exposing vector in P_before row space (length m_before) */
    mpq_t  *z_before;         /* A_before^T v_step in K_before \ {0} (length n_before) */
    int    *lin_map;          /* length n_lin_before: new linear index or -1 if zeroed */
    int    *cone_kind;        /* length n_cones_before: 0=zero, 1=collapsed->lin, 2=kept */
    int    *cone_target;      /* new linear index (if 1) or new cone index (if 2) */
    mpq_t **ray_dirs;         /* for cone_kind[q]==1: exact ray d = (1, -z_u/z_0) of length k_q */
    int     cones_zeroed;
    int     cones_collapsed;

    /* Used when is_row_prune == 1 (row-drop step): */
    int    *kept_rows;        /* length m_after: row index in P_before */
    int     m_after;
} fx_fr_step_t;

static void fx_fr_step_free(fx_fr_step_t *st) {
    if (!st) return;
    if (!st->is_row_prune) {
        if (st->v_step)   fx_mpq_free(st->v_step, (size_t)(st->P_before.m > 0 ? st->P_before.m : 1));
        if (st->z_before) fx_mpq_free(st->z_before, (size_t)(st->P_before.n > 0 ? st->P_before.n : 1));
        if (st->ray_dirs) {
            for (int q = 0; q < st->P_before.n_cones; ++q) {
                if (st->ray_dirs[q]) fx_mpq_free(st->ray_dirs[q], (size_t)st->P_before.cone_dims[q]);
            }
            free(st->ray_dirs);
        }
        free(st->lin_map);
        free(st->cone_kind);
        free(st->cone_target);
    } else {
        free(st->kept_rows);
    }
    fx_socp_prob_free(&st->P_before);
    memset(st, 0, sizeof(*st));
}

/* Apply a verified exposing vector v (with b^T v == 0, z = A^T v in K \ {0}) to P,
 * producing reduced P_next and populating fr_step. Returns 1 if reduced, 0 if no-op. */
static int fx_socp_apply_exposing_vec(
    const fx_socp_prob_t *P, const mpq_t *v, const mpq_t *z,
    fx_socp_prob_t *P_next, fx_fr_step_t *st)
{
    memset(st, 0, sizeof(*st));
    st->is_row_prune = 0;
    fx_socp_prob_copy(P, &st->P_before);
    st->v_step   = fx_mpq_alloc((size_t)(P->m > 0 ? P->m : 1));
    st->z_before = fx_mpq_alloc((size_t)(P->n > 0 ? P->n : 1));
    for (int i = 0; i < P->m; ++i) mpq_set(st->v_step[i], v[i]);
    for (int j = 0; j < P->n; ++j) mpq_set(st->z_before[j], z[j]);

    st->lin_map     = (int *)malloc((size_t)(P->n_lin > 0 ? P->n_lin : 1) * sizeof(int));
    st->cone_kind   = (int *)malloc((size_t)(P->n_cones > 0 ? P->n_cones : 1) * sizeof(int));
    st->cone_target = (int *)malloc((size_t)(P->n_cones > 0 ? P->n_cones : 1) * sizeof(int));
    st->ray_dirs    = (mpq_t **)calloc((size_t)(P->n_cones > 0 ? P->n_cones : 1), sizeof(mpq_t *));

    int new_n_lin = 0;
    int new_n_cones = 0;
    int any_change = 0;

    for (int j = 0; j < P->n_lin; ++j) {
        if (mpq_sgn(z[j]) > 0) {
            st->lin_map[j] = -1;
            any_change = 1;
        } else {
            st->lin_map[j] = new_n_lin++;
        }
    }

    for (int q = 0; q < P->n_cones; ++q) {
        int k = P->cone_dims[q];
        int off = P->cone_off[q];
        int cls = fx_lorentz_classify_mpq(k, z + off);
        if (cls == 2) {
            /* Strictly interior exposing vector -> entire cone zeroed! */
            st->cone_kind[q] = 0;
            st->cone_target[q] = -1;
            st->cones_zeroed++;
            any_change = 1;
        } else if (cls == 1) {
            /* Boundary extreme ray -> collapse Q_k to 1D linear var along d = (1, -z_u/z_0) */
            st->cone_kind[q] = 1;
            st->cone_target[q] = new_n_lin++;
            st->cones_collapsed++;
            any_change = 1;
            st->ray_dirs[q] = fx_mpq_alloc((size_t)k);
            mpq_set_ui(st->ray_dirs[q][0], 1, 1);
            for (int t = 1; t < k; ++t) {
                mpq_div(st->ray_dirs[q][t], z[off + t], z[off]);
                mpq_neg(st->ray_dirs[q][t], st->ray_dirs[q][t]);
            }
        } else {
            st->cone_kind[q] = 2;
            st->cone_target[q] = new_n_cones++;
        }
    }

    if (!any_change) {
        fx_fr_step_free(st);
        return 0;
    }

    /* Build reduced problem P_next = (A T, b, T^T c) */
    memset(P_next, 0, sizeof(*P_next));
    P_next->m = P->m;
    P_next->n_lin = new_n_lin;
    P_next->n_cones = new_n_cones;
    P_next->cone_dims = (int *)malloc((size_t)(new_n_cones > 0 ? new_n_cones : 1) * sizeof(int));
    int new_n = new_n_lin;
    for (int q = 0; q < P->n_cones; ++q) {
        if (st->cone_kind[q] == 2) {
            P_next->cone_dims[st->cone_target[q]] = P->cone_dims[q];
            new_n += P->cone_dims[q];
        }
    }
    P_next->n = new_n;
    fx_socp_build_cone_off(P_next);

    P_next->b_q = fx_mpq_alloc((size_t)(P->m > 0 ? P->m : 1));
    P_next->orig_row_map = (int *)malloc((size_t)(P->m > 0 ? P->m : 1) * sizeof(int));
    for (int i = 0; i < P->m; ++i) {
        mpq_set(P_next->b_q[i], P->b_q[i]);
        P_next->orig_row_map[i] = P->orig_row_map[i];
    }
    P_next->c_q = fx_mpq_alloc((size_t)(new_n > 0 ? new_n : 1));

    /* Collect reduced columns in CSC */
    int cap_nnz = P->nnz + P->m + 16;
    P_next->cptr = (int *)malloc((size_t)(new_n + 1) * sizeof(int));
    int *ridx_buf = (int *)malloc((size_t)cap_nnz * sizeof(int));
    mpq_t *val_buf = fx_mpq_alloc((size_t)cap_nnz);
    int nnz_cur = 0;
    P_next->cptr[0] = 0;

    mpq_t *col_acc = fx_mpq_alloc((size_t)(P->m > 0 ? P->m : 1));
    mpq_t prod; mpq_init(prod);

    /* Helper macro to ensure capacity */
    #define ENSURE_NNZ(need) do { \
        if (nnz_cur + (need) > cap_nnz) { \
            int ncap = cap_nnz * 2 + (need) + 16; \
            ridx_buf = (int *)realloc(ridx_buf, (size_t)ncap * sizeof(int)); \
            mpq_t *nv = fx_mpq_alloc((size_t)ncap); \
            for (int _k = 0; _k < nnz_cur; ++_k) mpq_set(nv[_k], val_buf[_k]); \
            fx_mpq_free(val_buf, (size_t)cap_nnz); \
            val_buf = nv; cap_nnz = ncap; \
        } \
    } while (0)

    int col_out = 0;
    /* 1. Kept original linear vars */
    for (int j = 0; j < P->n_lin; ++j) {
        if (st->lin_map[j] < 0) continue;
        mpq_set(P_next->c_q[col_out], P->c_q[j]);
        int clen = P->cptr[j + 1] - P->cptr[j];
        ENSURE_NNZ(clen);
        for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
            ridx_buf[nnz_cur] = P->ridx[p];
            mpq_set(val_buf[nnz_cur], P->val_q[p]);
            nnz_cur++;
        }
        col_out++;
        P_next->cptr[col_out] = nnz_cur;
    }

    /* 2. Collapsed Lorentz cones -> new linear vars */
    for (int q = 0; q < P->n_cones; ++q) {
        if (st->cone_kind[q] != 1) continue;
        int k = P->cone_dims[q];
        int off = P->cone_off[q];
        mpq_t *d = st->ray_dirs[q];
        /* c_new = c_q^T d */
        mpq_set_ui(P_next->c_q[col_out], 0, 1);
        for (int i = 0; i < P->m; ++i) mpq_set_ui(col_acc[i], 0, 1);
        for (int t = 0; t < k; ++t) {
            if (mpq_sgn(d[t]) == 0) continue;
            mpq_mul(prod, P->c_q[off + t], d[t]);
            mpq_add(P_next->c_q[col_out], P_next->c_q[col_out], prod);
            for (int p = P->cptr[off + t]; p < P->cptr[off + t + 1]; ++p) {
                mpq_mul(prod, P->val_q[p], d[t]);
                mpq_add(col_acc[P->ridx[p]], col_acc[P->ridx[p]], prod);
            }
        }
        ENSURE_NNZ(P->m);
        for (int i = 0; i < P->m; ++i) {
            if (mpq_sgn(col_acc[i]) != 0) {
                ridx_buf[nnz_cur] = i;
                mpq_set(val_buf[nnz_cur], col_acc[i]);
                nnz_cur++;
            }
        }
        col_out++;
        P_next->cptr[col_out] = nnz_cur;
    }

    /* 3. Kept Lorentz cones */
    for (int q = 0; q < P->n_cones; ++q) {
        if (st->cone_kind[q] != 2) continue;
        int k = P->cone_dims[q];
        int off = P->cone_off[q];
        for (int t = 0; t < k; ++t) {
            int j = off + t;
            mpq_set(P_next->c_q[col_out], P->c_q[j]);
            int clen = P->cptr[j + 1] - P->cptr[j];
            ENSURE_NNZ(clen);
            for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
                ridx_buf[nnz_cur] = P->ridx[p];
                mpq_set(val_buf[nnz_cur], P->val_q[p]);
                nnz_cur++;
            }
            col_out++;
            P_next->cptr[col_out] = nnz_cur;
        }
    }
    #undef ENSURE_NNZ

    P_next->nnz = nnz_cur;
    P_next->ridx = (int *)malloc((size_t)(nnz_cur > 0 ? nnz_cur : 1) * sizeof(int));
    P_next->val_q = fx_mpq_alloc((size_t)(nnz_cur > 0 ? nnz_cur : 1));
    for (int k = 0; k < nnz_cur; ++k) {
        P_next->ridx[k] = ridx_buf[k];
        mpq_set(P_next->val_q[k], val_buf[k]);
    }
    free(ridx_buf);
    fx_mpq_free(val_buf, (size_t)cap_nnz);
    fx_mpq_free(col_acc, (size_t)(P->m > 0 ? P->m : 1));
    mpq_clear(prod);

    fx_socp_sync_f64(P_next);
    return 1;
}

/* Prune identically zero rows (or certify infeasibility if b_i != 0 on a zero row),
 * and also detect linearly dependent rows when m > n or float64 flags rank deficiency.
 * Returns:
 *   0: no rows pruned (full row rank)
 *   1: pruned >= 1 redundant rows -> P_next & st populated
 *  -4 (FX_ERR_INFEASIBLE): exact Farkas ray y_farkas (length P->m) populated! */
static int fx_socp_prune_rows_mpq(
    const fx_socp_prob_t *P,
    fx_socp_prob_t *P_next, fx_fr_step_t *st,
    mpq_t *y_farkas_out)
{
    if (P->m <= 0) return 0;
    int *row_nnz = (int *)calloc((size_t)P->m, sizeof(int));
    for (int k = 0; k < P->nnz; ++k) row_nnz[P->ridx[k]]++;

    int zero_count = 0;
    for (int i = 0; i < P->m; ++i) {
        if (row_nnz[i] == 0) {
            if (mpq_sgn(P->b_q[i]) != 0) {
                /* Zero row with nonzero RHS => immediate exact Farkas ray! */
                for (int r = 0; r < P->m; ++r) mpq_set_ui(y_farkas_out[r], 0, 1);
                mpq_set_si(y_farkas_out[i], mpq_sgn(P->b_q[i]) > 0 ? 1 : -1, 1);
                free(row_nnz);
                return FX_ERR_INFEASIBLE;
            }
            zero_count++;
        }
    }

    int *keep = (int *)malloc((size_t)P->m * sizeof(int));
    for (int i = 0; i < P->m; ++i) keep[i] = (row_nnz[i] > 0) ? 1 : 0;
    free(row_nnz);

    /* If no zero rows were found and we have rows, check linear dependence via exact small RREF
     * when m <= 128 or m > n (keeps reduced A strictly full row rank!) */
    int dep_found = 0;
    if (zero_count == 0 && (P->m > P->n || P->m <= 96)) {
        /* Quick float64 Gram-Schmidt / pivoted Gaussian on rows of A to suspect dependent rows */
        int m = P->m, n = P->n;
        double *R = (double *)calloc((size_t)m * (size_t)(n > 0 ? n : 1), sizeof(double));
        for (int j = 0; j < n; ++j) {
            for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
                R[(size_t)P->ridx[p] * (size_t)n + (size_t)j] = P->val_d[p];
            }
        }
        int *row_perm = (int *)malloc((size_t)m * sizeof(int));
        for (int i = 0; i < m; ++i) row_perm[i] = i;
        int rank = 0;
        for (int col = 0; col < n && rank < m; ++col) {
            int piv = -1;
            double best = 1e-11;
            for (int r = rank; r < m; ++r) {
                double v = fabs(R[(size_t)row_perm[r] * (size_t)n + (size_t)col]);
                if (v > best) { best = v; piv = r; }
            }
            if (piv < 0) continue;
            int tmp = row_perm[rank]; row_perm[rank] = row_perm[piv]; row_perm[piv] = tmp;
            double *pr = R + (size_t)row_perm[rank] * (size_t)n;
            double invp = 1.0 / pr[col];
            for (int r = rank + 1; r < m; ++r) {
                double *rr = R + (size_t)row_perm[r] * (size_t)n;
                double fac = rr[col] * invp;
                if (fabs(fac) < 1e-16) continue;
                rr[col] = 0.0;
                for (int c = col + 1; c < n; ++c) rr[c] -= fac * pr[c];
            }
            rank++;
        }
        free(R);

        if (rank < m) {
            /* Exact rational verification of row dependence via exact RREF on [A | I_m] */
            int r_cols = n + m;
            mpq_t *M = fx_mpq_alloc((size_t)m * (size_t)r_cols);
            for (int j = 0; j < n; ++j) {
                for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
                    mpq_set(M[(size_t)P->ridx[p] * (size_t)r_cols + (size_t)j], P->val_q[p]);
                }
            }
            for (int i = 0; i < m; ++i) mpq_set_ui(M[(size_t)i * (size_t)r_cols + (size_t)(n + i)], 1, 1);

            int *orig_of_r = (int *)malloc((size_t)m * sizeof(int));
            for (int i = 0; i < m; ++i) orig_of_r[i] = i;
            mpq_t fac, prod; mpq_init(fac); mpq_init(prod);
            int erank = 0;
            for (int col = 0; col < n && erank < m; ++col) {
                int piv = -1;
                for (int r = erank; r < m; ++r) {
                    if (mpq_sgn(M[(size_t)r * (size_t)r_cols + (size_t)col]) != 0) { piv = r; break; }
                }
                if (piv < 0) continue;
                if (piv != erank) {
                    for (int c = col; c < r_cols; ++c)
                        mpq_swap(M[(size_t)erank * (size_t)r_cols + (size_t)c],
                                 M[(size_t)piv * (size_t)r_cols + (size_t)c]);
                    int ti = orig_of_r[erank]; orig_of_r[erank] = orig_of_r[piv]; orig_of_r[piv] = ti;
                }
                mpq_t *pr = M + (size_t)erank * (size_t)r_cols;
                for (int r = erank + 1; r < m; ++r) {
                    mpq_t *rr = M + (size_t)r * (size_t)r_cols;
                    if (mpq_sgn(rr[col]) == 0) continue;
                    mpq_div(fac, rr[col], pr[col]);
                    mpq_set_ui(rr[col], 0, 1);
                    for (int c = col + 1; c < r_cols; ++c) {
                        if (mpq_sgn(pr[c]) == 0) continue;
                        mpq_mul(prod, fac, pr[c]);
                        mpq_sub(rr[c], rr[c], prod);
                    }
                }
                erank++;
            }

            /* Rows erank..m-1 have A-part identically 0! Their right half y_row satisfies A^T y_row = 0. */
            mpq_t by; mpq_init(by);
            for (int r = erank; r < m; ++r) {
                mpq_t *y_row = M + (size_t)r * (size_t)r_cols + n;
                fx_mpq_dot(m, P->b_q, y_row, by);
                if (mpq_sgn(by) != 0) {
                    /* Exact infeasibility: A^T y = 0 in K, b^T y > 0! */
                    int sgn = mpq_sgn(by);
                    for (int i = 0; i < m; ++i) {
                        if (sgn > 0) mpq_set(y_farkas_out[i], y_row[i]);
                        else mpq_neg(y_farkas_out[i], y_row[i]);
                    }
                    mpq_clear(by); mpq_clear(fac); mpq_clear(prod);
                    free(orig_of_r); free(row_perm); free(keep);
                    fx_mpq_free(M, (size_t)m * (size_t)r_cols);
                    return FX_ERR_INFEASIBLE;
                }
                keep[orig_of_r[r]] = 0;
                dep_found++;
            }
            mpq_clear(by); mpq_clear(fac); mpq_clear(prod);
            free(orig_of_r);
            fx_mpq_free(M, (size_t)m * (size_t)r_cols);
        }
        free(row_perm);
    }

    if (zero_count == 0 && dep_found == 0) {
        free(keep);
        return 0;
    }

    /* Build row-pruned problem P_next & record step */
    int new_m = 0;
    int *old_to_new = (int *)malloc((size_t)P->m * sizeof(int));
    for (int i = 0; i < P->m; ++i) {
        if (keep[i]) old_to_new[i] = new_m++;
        else old_to_new[i] = -1;
    }

    memset(st, 0, sizeof(*st));
    st->is_row_prune = 1;
    fx_socp_prob_copy(P, &st->P_before);
    st->m_after = new_m;
    st->kept_rows = (int *)malloc((size_t)(new_m > 0 ? new_m : 1) * sizeof(int));
    int pos = 0;
    for (int i = 0; i < P->m; ++i) if (keep[i]) st->kept_rows[pos++] = i;

    memset(P_next, 0, sizeof(*P_next));
    P_next->m = new_m;
    P_next->n = P->n;
    P_next->n_lin = P->n_lin;
    P_next->n_cones = P->n_cones;
    P_next->cone_dims = (int *)malloc((size_t)(P->n_cones > 0 ? P->n_cones : 1) * sizeof(int));
    if (P->n_cones > 0) memcpy(P_next->cone_dims, P->cone_dims, (size_t)P->n_cones * sizeof(int));
    fx_socp_build_cone_off(P_next);

    P_next->b_q = fx_mpq_alloc((size_t)(new_m > 0 ? new_m : 1));
    P_next->orig_row_map = (int *)malloc((size_t)(new_m > 0 ? new_m : 1) * sizeof(int));
    for (int i = 0; i < new_m; ++i) {
        int oi = st->kept_rows[i];
        mpq_set(P_next->b_q[i], P->b_q[oi]);
        P_next->orig_row_map[i] = P->orig_row_map[oi];
    }
    P_next->c_q = fx_mpq_alloc((size_t)(P->n > 0 ? P->n : 1));
    for (int j = 0; j < P->n; ++j) mpq_set(P_next->c_q[j], P->c_q[j]);

    P_next->cptr = (int *)malloc((size_t)(P->n + 1) * sizeof(int));
    int *ridx_buf = (int *)malloc((size_t)(P->nnz > 0 ? P->nnz : 1) * sizeof(int));
    mpq_t *val_buf = fx_mpq_alloc((size_t)(P->nnz > 0 ? P->nnz : 1));
    int nnz_new = 0;
    P_next->cptr[0] = 0;
    for (int j = 0; j < P->n; ++j) {
        for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
            int nr = old_to_new[P->ridx[p]];
            if (nr >= 0) {
                ridx_buf[nnz_new] = nr;
                mpq_set(val_buf[nnz_new], P->val_q[p]);
                nnz_new++;
            }
        }
        P_next->cptr[j + 1] = nnz_new;
    }
    P_next->nnz = nnz_new;
    P_next->ridx = (int *)malloc((size_t)(nnz_new > 0 ? nnz_new : 1) * sizeof(int));
    P_next->val_q = fx_mpq_alloc((size_t)(nnz_new > 0 ? nnz_new : 1));
    for (int k = 0; k < nnz_new; ++k) {
        P_next->ridx[k] = ridx_buf[k];
        mpq_set(P_next->val_q[k], val_buf[k]);
    }
    free(ridx_buf);
    fx_mpq_free(val_buf, (size_t)(P->nnz > 0 ? P->nnz : 1));
    free(old_to_new);
    free(keep);
    fx_socp_sync_f64(P_next);
    return 1;
}

/* Test candidate exposing vector v (length P->m) in exact mpq_t:
 *  Returns:
 *    0: not a valid exposing vector
 *    1: valid exposing vector (b^T v == 0, z = A^T v in K \ {0}) -> z_out populated
 *   -4: immediate exact Farkas infeasibility (b^T v < 0, z = A^T v in K)!
 *       (sets y_farkas = -v so b^T y_farkas > 0 and -A^T y_farkas = z in K!) */
static int fx_socp_test_exposing_vec(
    const fx_socp_prob_t *P, const mpq_t *v,
    mpq_t *z_out, mpq_t *y_farkas_out)
{
    mpq_t bv; mpq_init(bv);
    fx_mpq_dot(P->m, P->b_q, v, bv);
    int s_bv = mpq_sgn(bv);
    mpq_clear(bv);
    if (s_bv > 0) return 0;

    fx_socp_ATy_mpq(P, v, z_out);
    int nz = 0;
    if (!fx_socp_in_cone_mpq(P, z_out, &nz, NULL)) return 0;

    if (s_bv < 0) {
        for (int i = 0; i < P->m; ++i) mpq_neg(y_farkas_out[i], v[i]);
        return FX_ERR_INFEASIBLE;
    }
    return nz ? 1 : 0;
}

/* Exact fast scan for single-row (v = +-e_i) and pair-row (v = +-(b_j e_i - b_i e_j))
 * exposing vectors or Farkas infeasibility rays. */
static int fx_socp_scan_exposing_rows(
    const fx_socp_prob_t *P, mpq_t *v_out, mpq_t *z_out, mpq_t *y_farkas_out)
{
    if (P->m <= 0 || P->n <= 0) return 0;

    /* Build CSR row views for O(nnz) single-row checks */
    int *rcnt = (int *)calloc((size_t)P->m, sizeof(int));
    for (int k = 0; k < P->nnz; ++k) rcnt[P->ridx[k]]++;
    int *rptr = (int *)malloc((size_t)(P->m + 1) * sizeof(int));
    rptr[0] = 0;
    for (int i = 0; i < P->m; ++i) rptr[i + 1] = rptr[i] + rcnt[i];
    int *rcur = (int *)malloc((size_t)P->m * sizeof(int));
    memcpy(rcur, rptr, (size_t)P->m * sizeof(int));
    int *rcidx = (int *)malloc((size_t)(P->nnz > 0 ? P->nnz : 1) * sizeof(int));
    int *rsrc  = (int *)malloc((size_t)(P->nnz > 0 ? P->nnz : 1) * sizeof(int));
    for (int j = 0; j < P->n; ++j) {
        for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
            int r = P->ridx[p];
            int pos = rcur[r]++;
            rcidx[pos] = j;
            rsrc[pos] = p;
        }
    }
    free(rcnt); free(rcur);

    mpq_t *row_v = fx_mpq_alloc((size_t)P->n);
    int found = 0;

    /* Pass 1: Single rows v = +e_i and v = -e_i */
    for (int i = 0; i < P->m && !found; ++i) {
        if (rptr[i] == rptr[i + 1]) continue;
        int sb = mpq_sgn(P->b_q[i]);
        for (int sign = 1; sign >= -1; sign -= 2) {
            if (sign * sb > 0) continue; /* need sign * b_i <= 0 */
            for (int p = rptr[i]; p < rptr[i + 1]; ++p) {
                int j = rcidx[p];
                if (sign > 0) mpq_set(row_v[j], P->val_q[rsrc[p]]);
                else mpq_neg(row_v[j], P->val_q[rsrc[p]]);
            }
            int nz = 0;
            int ok = fx_socp_in_cone_mpq(P, row_v, &nz, NULL);
            if (ok && (sign * sb < 0 || nz)) {
                for (int r = 0; r < P->m; ++r) mpq_set_ui(v_out[r], 0, 1);
                mpq_set_si(v_out[i], sign, 1);
                if (sign * sb < 0) {
                    for (int r = 0; r < P->m; ++r) mpq_neg(y_farkas_out[r], v_out[r]);
                    found = FX_ERR_INFEASIBLE;
                } else {
                    for (int j = 0; j < P->n; ++j) mpq_set(z_out[j], row_v[j]);
                    found = 1;
                }
            }
            for (int p = rptr[i]; p < rptr[i + 1]; ++p) mpq_set_ui(row_v[rcidx[p]], 0, 1);
            if (found) break;
        }
    }

    /* Pass 2: Pair-row combinations v = +-(b_j e_i - b_i e_j) with b_i != 0, b_j != 0 (m <= 96) */
    if (!found && P->m <= 96) {
        mpq_t prod; mpq_init(prod);
        for (int i = 0; i < P->m && !found; ++i) {
            if (mpq_sgn(P->b_q[i]) == 0 || rptr[i] == rptr[i + 1]) continue;
            for (int j = i + 1; j < P->m && !found; ++j) {
                if (mpq_sgn(P->b_q[j]) == 0 || rptr[j] == rptr[j + 1]) continue;
                /* Compute z = b_j * a_i - b_i * a_j */
                for (int p = rptr[i]; p < rptr[i + 1]; ++p) {
                    mpq_mul(row_v[rcidx[p]], P->b_q[j], P->val_q[rsrc[p]]);
                }
                for (int p = rptr[j]; p < rptr[j + 1]; ++p) {
                    mpq_mul(prod, P->b_q[i], P->val_q[rsrc[p]]);
                    mpq_sub(row_v[rcidx[p]], row_v[rcidx[p]], prod);
                }
                int nz = 0;
                if (fx_socp_in_cone_mpq(P, row_v, &nz, NULL) && nz) {
                    for (int r = 0; r < P->m; ++r) mpq_set_ui(v_out[r], 0, 1);
                    mpq_set(v_out[i], P->b_q[j]);
                    mpq_neg(v_out[j], P->b_q[i]);
                    for (int c = 0; c < P->n; ++c) mpq_set(z_out[c], row_v[c]);
                    found = 1;
                } else {
                    /* Try negated: -z */
                    for (int p = rptr[i]; p < rptr[i + 1]; ++p) mpq_neg(row_v[rcidx[p]], row_v[rcidx[p]]);
                    for (int p = rptr[j]; p < rptr[j + 1]; ++p) {
                        /* careful not to double-negate shared cols: just negate all touched?
                         * Safer: clear and compute -b_j a_i + b_i a_j */
                        mpq_set_ui(row_v[rcidx[p]], 0, 1);
                    }
                    for (int p = rptr[i]; p < rptr[i + 1]; ++p) mpq_set_ui(row_v[rcidx[p]], 0, 1);
                    for (int p = rptr[j]; p < rptr[j + 1]; ++p) {
                        mpq_mul(row_v[rcidx[p]], P->b_q[i], P->val_q[rsrc[p]]);
                    }
                    for (int p = rptr[i]; p < rptr[i + 1]; ++p) {
                        mpq_mul(prod, P->b_q[j], P->val_q[rsrc[p]]);
                        mpq_sub(row_v[rcidx[p]], row_v[rcidx[p]], prod);
                    }
                    if (fx_socp_in_cone_mpq(P, row_v, &nz, NULL) && nz) {
                        for (int r = 0; r < P->m; ++r) mpq_set_ui(v_out[r], 0, 1);
                        mpq_neg(v_out[i], P->b_q[j]);
                        mpq_set(v_out[j], P->b_q[i]);
                        for (int c = 0; c < P->n; ++c) mpq_set(z_out[c], row_v[c]);
                        found = 1;
                    }
                }
                for (int p = rptr[i]; p < rptr[i + 1]; ++p) mpq_set_ui(row_v[rcidx[p]], 0, 1);
                for (int p = rptr[j]; p < rptr[j + 1]; ++p) mpq_set_ui(row_v[rcidx[p]], 0, 1);
            }
        }
        mpq_clear(prod);
    }

    fx_mpq_free(row_v, (size_t)P->n);
    free(rptr); free(rcidx); free(rsrc);
    return found;
}

/* Compute integer ceiling of an mpq_t (or 0 if <= 0) as mpz_t */
static void fx_mpq_ceil_pos_z(const mpq_t q, mpz_t out) {
    if (mpq_sgn(q) <= 0) {
        mpz_set_ui(out, 0);
        return;
    }
    mpz_cdiv_q(out, mpq_numref(q), mpq_denref(q));
}

/* Lift primal x and dual y backwards through one FR / row-prune step.
 * is_farkas == 0: OPTIMAL lift (keep s = c - A^T y in int(K), preserve b^T y)
 * is_farkas == 1: FARKAS lift  (keep s = -A^T y in int(K), preserve b^T y > 0) */
static int fx_socp_lift_step(
    const fx_fr_step_t *st, int is_farkas,
    const mpq_t *x_after, const mpq_t *y_after,
    mpq_t *x_before, mpq_t *y_before)
{
    const fx_socp_prob_t *Pb = &st->P_before;

    if (st->is_row_prune) {
        if (!is_farkas && x_before && x_after) {
            for (int j = 0; j < Pb->n; ++j) mpq_set(x_before[j], x_after[j]);
        }
        for (int i = 0; i < Pb->m; ++i) mpq_set_ui(y_before[i], 0, 1);
        for (int i = 0; i < st->m_after; ++i) mpq_set(y_before[st->kept_rows[i]], y_after[i]);
        return 1;
    }

    /* Primal lift: x_before = T x_after */
    if (!is_farkas && x_before) {
        for (int j = 0; j < Pb->n; ++j) mpq_set_ui(x_before[j], 0, 1);
        for (int j = 0; j < Pb->n_lin; ++j) {
            if (st->lin_map[j] >= 0) mpq_set(x_before[j], x_after[st->lin_map[j]]);
        }
        /* Reconstruct cone_off of P_after */
        int n_lin_after = 0;
        for (int j = 0; j < Pb->n_lin; ++j) if (st->lin_map[j] >= 0) n_lin_after++;
        for (int q = 0; q < Pb->n_cones; ++q) if (st->cone_kind[q] == 1) n_lin_after++;
        int off_after = n_lin_after;
        for (int q = 0; q < Pb->n_cones; ++q) {
            int k = Pb->cone_dims[q];
            int off_b = Pb->cone_off[q];
            if (st->cone_kind[q] == 1) {
                const mpq_t *tau = &x_after[st->cone_target[q]];
                for (int t = 0; t < k; ++t) mpq_mul(x_before[off_b + t], *tau, st->ray_dirs[q][t]);
            } else if (st->cone_kind[q] == 2) {
                for (int t = 0; t < k; ++t) mpq_set(x_before[off_b + t], x_after[off_after + t]);
                off_after += k;
            }
        }
    }

    /* Dual lift: start with y_before = y_after, then shift y_before -= alpha * v_step */
    for (int i = 0; i < Pb->m; ++i) mpq_set(y_before[i], y_after[i]);
    mpq_t *s0 = fx_mpq_alloc((size_t)(Pb->n > 0 ? Pb->n : 1));
    fx_socp_ATy_mpq(Pb, y_before, s0);
    for (int j = 0; j < Pb->n; ++j) {
        if (is_farkas) mpq_neg(s0[j], s0[j]);
        else mpq_sub(s0[j], Pb->c_q[j], s0[j]);
    }

    /* Find exact positive integer alpha so s0 + alpha * z_before is strictly interior
     * on all reduced components (zeroed linear, zeroed cones, collapsed cones). */
    mpz_t alpha_z, req_z;
    mpz_init_set_ui(alpha_z, 0);
    mpz_init(req_z);
    mpq_t tmp, tmp2, B_q, C_q, Qz, alpha_q, val_q;
    mpq_init(tmp); mpq_init(tmp2); mpq_init(B_q); mpq_init(C_q);
    mpq_init(Qz); mpq_init(alpha_q); mpq_init(val_q);

    /* 1. Zeroed linear coordinates */
    for (int j = 0; j < Pb->n_lin; ++j) {
        if (st->lin_map[j] >= 0) continue; /* z[j] == 0 */
        /* Need s0[j] + alpha * z[j] > 0 */
        if (mpq_sgn(s0[j]) <= 0) {
            mpq_neg(tmp, s0[j]);
            mpq_div(tmp, tmp, st->z_before[j]);
            fx_mpq_ceil_pos_z(tmp, req_z);
            mpz_add_ui(req_z, req_z, 1);
            if (mpz_cmp(req_z, alpha_z) > 0) mpz_set(alpha_z, req_z);
        }
    }

    /* 2. Zeroed or collapsed Lorentz cones */
    int lift_ok = 1;
    for (int q = 0; q < Pb->n_cones; ++q) {
        if (st->cone_kind[q] == 2) continue;
        int k = Pb->cone_dims[q];
        int off = Pb->cone_off[q];
        const mpq_t *sq = s0 + off;
        const mpq_t *zq = st->z_before + off;

        /* Ensure sq[0] + alpha * zq[0] > 0 */
        if (mpq_sgn(sq[0]) <= 0) {
            mpq_neg(tmp, sq[0]);
            mpq_div(tmp, tmp, zq[0]);
            fx_mpq_ceil_pos_z(tmp, req_z);
            mpz_add_ui(req_z, req_z, 1);
            if (mpz_cmp(req_z, alpha_z) > 0) mpz_set(alpha_z, req_z);
        }

        /* Compute Lorentz forms:
         * Q(sq + a zq) = Qz * a^2 + 2 * B_q * a + C_q */
        mpq_mul(Qz, zq[0], zq[0]);
        mpq_mul(B_q, sq[0], zq[0]);
        mpq_mul(C_q, sq[0], sq[0]);
        for (int t = 1; t < k; ++t) {
            mpq_mul(tmp, zq[t], zq[t]); mpq_sub(Qz, Qz, tmp);
            mpq_mul(tmp, sq[t], zq[t]); mpq_sub(B_q, B_q, tmp);
            mpq_mul(tmp, sq[t], sq[t]); mpq_sub(C_q, C_q, tmp);
        }

        if (st->cone_kind[q] == 1) {
            /* Collapsed cone: Qz == 0, need 2 * B_q * alpha + C_q > 0 */
            int sB = mpq_sgn(B_q);
            if (sB > 0) {
                if (mpq_sgn(C_q) <= 0) {
                    mpq_neg(tmp, C_q);
                    mpq_add(tmp2, B_q, B_q);
                    mpq_div(tmp, tmp, tmp2);
                    fx_mpq_ceil_pos_z(tmp, req_z);
                    mpz_add_ui(req_z, req_z, 1);
                    if (mpz_cmp(req_z, alpha_z) > 0) mpz_set(alpha_z, req_z);
                }
            } else if (sB == 0) {
                /* Only feasible if already C_q >= 0 and sq[0] >= 0 */
                if (mpq_sgn(C_q) < 0 || mpq_sgn(sq[0]) < 0) lift_ok = 0;
            } else {
                lift_ok = 0;
            }
        } else {
            /* Zeroed cone: Qz > 0 strictly! Double alpha_z until Q(sq + a zq) > 0 */
            if (mpz_sgn(alpha_z) == 0 && mpq_sgn(C_q) <= 0) mpz_set_ui(alpha_z, 1);
            for (int iter = 0; iter < 120; ++iter) {
                mpq_set_z(alpha_q, alpha_z);
                /* val_q = Qz*a^2 + 2*B_q*a + C_q */
                mpq_mul(val_q, Qz, alpha_q);
                mpq_add(val_q, val_q, B_q);
                mpq_add(val_q, val_q, B_q);
                mpq_mul(val_q, val_q, alpha_q);
                mpq_add(val_q, val_q, C_q);
                if (mpq_sgn(val_q) > 0) break;
                if (mpz_sgn(alpha_z) == 0) mpz_set_ui(alpha_z, 1);
                else mpz_mul_2exp(alpha_z, alpha_z, 1);
            }
        }
    }

    if (mpz_sgn(alpha_z) > 0) {
        mpq_set_z(alpha_q, alpha_z);
        for (int i = 0; i < Pb->m; ++i) {
            if (mpq_sgn(st->v_step[i]) == 0) continue;
            mpq_mul(tmp, alpha_q, st->v_step[i]);
            mpq_sub(y_before[i], y_before[i], tmp);
        }
    }

    mpz_clear(alpha_z); mpz_clear(req_z);
    mpq_clear(tmp); mpq_clear(tmp2); mpq_clear(B_q); mpq_clear(C_q);
    mpq_clear(Qz); mpq_clear(alpha_q); mpq_clear(val_q);
    fx_mpq_free(s0, (size_t)(Pb->n > 0 ? Pb->n : 1));
    return lift_ok;
}

/* ============================================================================
 * 3. Native C11 Homogeneous Self-Dual (HSD) Nesterov-Todd Mehrotra IPM
 * ========================================================================== */

typedef struct {
    double *x;
    double *y;
    double *s;
    double  rel_gap;
    double  min_margin;
} fx_socp_snap_t;

#define FX_SOCP_MAX_SNAPS 12

typedef struct {
    int            outcome;     /* 0=OPT, 1=PINF, 2=DINF, 3=STALL */
    int            iters;
    int            n_snaps;
    fx_socp_snap_t snaps[FX_SOCP_MAX_SNAPS];
    double        *ray_y;       /* length m (PINF ray or stalled large-norm dual) */
    double        *ray_x;       /* length n (DINF ray) */
    double         best_gap;
} fx_ipm_res_t;

static void fx_ipm_res_free(fx_ipm_res_t *R) {
    if (!R) return;
    for (int i = 0; i < R->n_snaps; ++i) {
        free(R->snaps[i].x);
        free(R->snaps[i].y);
        free(R->snaps[i].s);
    }
    free(R->ray_y);
    free(R->ray_x);
    memset(R, 0, sizeof(*R));
}

/* Lorentz cone Jordan product: out = a o b */
static void fx_jprod(int n_lin, int n_cones, const int *cdims, const int *coff,
                     const double *a, const double *b, double *out) {
    for (int j = 0; j < n_lin; ++j) out[j] = a[j] * b[j];
    for (int q = 0; q < n_cones; ++q) {
        int k = cdims[q], off = coff[q];
        double dot = 0.0;
        for (int t = 0; t < k; ++t) dot += a[off + t] * b[off + t];
        out[off] = dot;
        double a0 = a[off], b0 = b[off];
        for (int t = 1; t < k; ++t) out[off + t] = a0 * b[off + t] + b0 * a[off + t];
    }
}

/* Jordan inverse division: out = lam^{-1} o v */
static void fx_jdiv(int n_lin, int n_cones, const int *cdims, const int *coff,
                    const double *lam, const double *v, double *out) {
    for (int j = 0; j < n_lin; ++j) out[j] = v[j] / lam[j];
    for (int q = 0; q < n_cones; ++q) {
        int k = cdims[q], off = coff[q];
        double l0 = lam[off], v0 = v[off];
        double l1_sq = 0.0, lv1 = 0.0;
        for (int t = 1; t < k; ++t) {
            l1_sq += lam[off + t] * lam[off + t];
            lv1   += lam[off + t] * v[off + t];
        }
        double det = l0 * l0 - l1_sq;
        if (det < 1e-300) det = 1e-300;
        double inv_det = 1.0 / det;
        /* Exact closed-form L(lam)^{-1} v for Lorentz cone:
         *  out_0 = (l0 * v0 - l1^T v1) / det
         *  out_1 = (v1 + ((l1^T v1 / l0 - v0) * l1 ...)) -> simpler:
         *  Since L(lam) out = v:
         *   l0 * out_0 + l1^T out_1 = v0
         *   out_0 * l1 + l0 * out_1 = v1  => out_1 = (v1 - out_0 * l1) / l0!
         *  Plug into eq 1: (l0 - l1^T l1 / l0) out_0 = v0 - l1^T v1 / l0
         *   => det * out_0 = l0 * v0 - l1^T v1! */
        double out0 = (l0 * v0 - lv1) * inv_det;
        out[off] = out0;
        double inv_l0 = 1.0 / l0;
        for (int t = 1; t < k; ++t) out[off + t] = (v[off + t] - out0 * lam[off + t]) * inv_l0;
    }
}

/* Exact step-to-boundary alpha_max in (0, 1] such that z + alpha * dz in K */
static double fx_step_to_boundary(int n_lin, int n_cones, const int *cdims, const int *coff,
                                  const double *z, const double *dz) {
    double amax = 1.0;
    for (int j = 0; j < n_lin; ++j) {
        if (dz[j] < 0.0) {
            double a = -z[j] / dz[j];
            if (a < amax) amax = a;
        }
    }
    for (int q = 0; q < n_cones; ++q) {
        int k = cdims[q], off = coff[q];
        double z0 = z[off], d0 = dz[off];
        if (d0 < 0.0) {
            double a0 = -z0 / d0;
            if (a0 < amax) amax = a0;
        }
        double a = d0 * d0, b = z0 * d0, c = z0 * z0;
        for (int t = 1; t < k; ++t) {
            double zt = z[off + t], dt = dz[off + t];
            a -= dt * dt;
            b -= zt * dt;
            c -= zt * zt;
        }
        if (c <= 0.0) return 0.0;
        double aq = 1e30;
        if (a < -1e-18 * c) {
            double disc = b * b - a * c;
            if (disc < 0.0) disc = 0.0;
            double sd = sqrt(disc);
            aq = (b <= 0.0) ? (c / (-b + sd)) : ((b + sd) / (-a));
        } else if (a > 1e-18 * c) {
            if (b < 0.0) {
                double disc = b * b - a * c;
                if (disc > 0.0) {
                    double sd = sqrt(disc);
                    aq = c / (-b + sd);
                }
            }
        } else {
            if (b < 0.0) aq = -c / (2.0 * b);
        }
        if (aq >= 0.0 && aq < amax) amax = aq;
    }
    if (amax < 0.0) amax = 0.0;
    return amax;
}

/* Verify strict interiority of z in K in float64 */
static double fx_cone_min_margin_f64(int n_lin, int n_cones, const int *cdims, const int *coff,
                                     const double *z) {
    double mm = 1e30;
    for (int j = 0; j < n_lin; ++j) if (z[j] < mm) mm = z[j];
    for (int q = 0; q < n_cones; ++q) {
        int k = cdims[q], off = coff[q];
        double u2 = 0.0;
        for (int t = 1; t < k; ++t) u2 += z[off + t] * z[off + t];
        double marg = z[off] - sqrt(u2);
        if (marg < mm) mm = marg;
    }
    return mm;
}

/* NT scaling data per cone */
typedef struct {
    double *d_lin;    /* length n_lin: sqrt(x_j / s_j) */
    double *eta;      /* length n_cones */
    double *wbar;     /* packed length sum(k_q): normalized wbar with wbar^T J wbar = 1 */
    double *vsqrt;    /* packed length sum(k_q): sqrt scaling vector v with P(v)^2 = P(wbar) */
} fx_nt_scale_t;

/* Compute Nesterov-Todd scaling so W s = W^{-1} x = lam */
static int fx_nt_compute(int n_lin, int n_cones, const int *cdims, const int *coff,
                         const double *x, const double *s,
                         fx_nt_scale_t *nt, double *lam) {
    for (int j = 0; j < n_lin; ++j) {
        if (x[j] <= 0.0 || s[j] <= 0.0) return 0;
        nt->d_lin[j] = sqrt(x[j] / s[j]);
        lam[j] = sqrt(x[j] * s[j]);
    }
    int pos = 0;
    for (int q = 0; q < n_cones; ++q) {
        int k = cdims[q], off = coff[q];
        double qx = x[off] * x[off], qs = s[off] * s[off];
        for (int t = 1; t < k; ++t) {
            qx -= x[off + t] * x[off + t];
            qs -= s[off + t] * s[off + t];
        }
        if (qx <= 1e-300 || qs <= 1e-300) return 0;
        double sqx = sqrt(qx), sqs = sqrt(qs);
        double eta = sqrt(sqx / sqs);
        nt->eta[q] = eta;

        double inv_sqx = 1.0 / sqx, inv_sqs = 1.0 / sqs;
        double xb_dot_sb = (x[off] * inv_sqx) * (s[off] * inv_sqs);
        for (int t = 1; t < k; ++t) {
            xb_dot_sb += (x[off + t] * inv_sqx) * (s[off + t] * inv_sqs);
        }
        double gamma = sqrt(0.5 * (1.0 + xb_dot_sb));
        if (gamma < 1.0) gamma = 1.0;
        double inv_2g = 0.5 / gamma;

        double *wb = nt->wbar + pos;
        wb[0] = (x[off] * inv_sqx + s[off] * inv_sqs) * inv_2g;
        for (int t = 1; t < k; ++t) {
            wb[t] = (x[off + t] * inv_sqx - s[off + t] * inv_sqs) * inv_2g;
        }

        double *vs = nt->vsqrt + pos;
        double denom_v = sqrt(2.0 * (wb[0] + 1.0));
        vs[0] = (wb[0] + 1.0) / denom_v;
        for (int t = 1; t < k; ++t) vs[t] = wb[t] / denom_v;

        /* lam = W s = eta * (2 * (vs^T s) * vs - J s) */
        double vs_dot_s = 0.0;
        for (int t = 0; t < k; ++t) vs_dot_s += vs[t] * s[off + t];
        lam[off] = eta * (2.0 * vs_dot_s * vs[0] - s[off]);
        for (int t = 1; t < k; ++t) lam[off + t] = eta * (2.0 * vs_dot_s * vs[t] + s[off + t]);

        pos += k;
    }
    return 1;
}

/* Apply W * u or W^{-1} * u */
static void fx_nt_apply_W(int n_lin, int n_cones, const int *cdims, const int *coff,
                          const fx_nt_scale_t *nt, int inv, const double *u, double *out) {
    if (!inv) {
        for (int j = 0; j < n_lin; ++j) out[j] = nt->d_lin[j] * u[j];
    } else {
        for (int j = 0; j < n_lin; ++j) out[j] = u[j] / nt->d_lin[j];
    }
    int pos = 0;
    for (int q = 0; q < n_cones; ++q) {
        int k = cdims[q], off = coff[q];
        const double *vs = nt->vsqrt + pos;
        double scale = inv ? (1.0 / nt->eta[q]) : nt->eta[q];
        if (!inv) {
            /* W u = eta * (2 * (vs^T u) * vs - J u) */
            double dot = 0.0;
            for (int t = 0; t < k; ++t) dot += vs[t] * u[off + t];
            out[off] = scale * (2.0 * dot * vs[0] - u[off]);
            for (int t = 1; t < k; ++t) out[off + t] = scale * (2.0 * dot * vs[t] + u[off + t]);
        } else {
            /* W^{-1} u = eta^{-1} * (2 * ((J vs)^T u) * (J vs) - J u) */
            double dot = vs[0] * u[off];
            for (int t = 1; t < k; ++t) dot -= vs[t] * u[off + t];
            out[off] = scale * (2.0 * dot * vs[0] - u[off]);
            for (int t = 1; t < k; ++t) out[off + t] = scale * (-2.0 * dot * vs[t] + u[off + t]);
        }
        pos += k;
    }
}

/* Symmetric KKT solver wrapper supporting both dense (N <= 320) and sparse (N > 320) */
typedef struct {
    int            N;
    int            use_dense;
    double        *K_orig;   /* dense copy for iterative refinement if use_dense */
    double        *LU_dense;
    int           *piv;
    /* sparse representation (always built for matvec & sparse LU when !use_dense) */
    int           *cptr;
    int           *ridx;
    double        *val;
    fx_slu_f64_t   slu;
    int            slu_valid;
} fx_kkt_f64_t;

static void fx_kkt_f64_free(fx_kkt_f64_t *K) {
    if (!K) return;
    free(K->K_orig);
    free(K->LU_dense);
    free(K->piv);
    free(K->cptr);
    free(K->ridx);
    free(K->val);
    if (K->slu_valid) fx_slu_f64_free(&K->slu);
    memset(K, 0, sizeof(*K));
}

/* Assemble and factor KKT matrix of size N = n + n_cones + m:
 *   [ D_x    U     A^T ] [ dx   ]   [ r1 ]
 *   [ U^T    I_r   0   ] [ zeta ] = [ 0  ]
 *   [ A      0   -dr*I ] [ dy   ]   [ r3 ]
 * where for linear j: D_x[j] = -1/d_j^2 - reg
 *       for cone q:   D_x[off] = +eta^{-2}, D_x[off+1..] = -eta^{-2},
 *                     U[off, q] = -sqrt(2)*eta^{-1}*wbar[0],
 *                     U[off+t, q] = +sqrt(2)*eta^{-1}*wbar[t]  (since u = J wbar!) */
static int fx_kkt_build_and_factor(
    int m, int n, int n_lin, int n_cones, const int *cdims, const int *coff,
    const int *A_cptr, const int *A_ridx, const double *A_val,
    const fx_nt_scale_t *nt, double reg, fx_kkt_f64_t *K)
{
    memset(K, 0, sizeof(*K));
    int N = n + n_cones + m;
    K->N = N;
    K->use_dense = (N <= 320) ? 1 : 0;

    if (K->use_dense) {
        K->K_orig   = (double *)calloc((size_t)N * (size_t)N, sizeof(double));
        K->LU_dense = (double *)malloc((size_t)N * (size_t)N * sizeof(double));
        K->piv      = (int *)malloc((size_t)N * sizeof(int));
        double *M = K->K_orig;

        for (int j = 0; j < n_lin; ++j) {
            double d2 = nt->d_lin[j] * nt->d_lin[j];
            M[(size_t)j * (size_t)N + (size_t)j] = -(1.0 / d2) - reg;
        }
        int pos = 0;
        const double s2 = 1.4142135623730950488;
        for (int q = 0; q < n_cones; ++q) {
            int k = cdims[q], off = coff[q];
            double inv_eta = 1.0 / nt->eta[q];
            double inv_e2  = inv_eta * inv_eta;
            const double *wb = nt->wbar + pos;
            int zcol = n + q;
            M[(size_t)off * (size_t)N + (size_t)off] = inv_e2 - reg;
            double u0 = -s2 * inv_eta * wb[0];
            M[(size_t)off * (size_t)N + (size_t)zcol] = u0;
            M[(size_t)zcol * (size_t)N + (size_t)off] = u0;
            for (int t = 1; t < k; ++t) {
                int j = off + t;
                M[(size_t)j * (size_t)N + (size_t)j] = -inv_e2 - reg;
                double ut = s2 * inv_eta * wb[t];
                M[(size_t)j * (size_t)N + (size_t)zcol] = ut;
                M[(size_t)zcol * (size_t)N + (size_t)j] = ut;
            }
            M[(size_t)zcol * (size_t)N + (size_t)zcol] = 1.0 + reg;
            pos += k;
        }
        /* A and A^T */
        for (int j = 0; j < n; ++j) {
            for (int p = A_cptr[j]; p < A_cptr[j + 1]; ++p) {
                int r = n + n_cones + A_ridx[p];
                double v = A_val[p];
                M[(size_t)r * (size_t)N + (size_t)j] = v;
                M[(size_t)j * (size_t)N + (size_t)r] = v;
            }
        }
        for (int i = 0; i < m; ++i) {
            int r = n + n_cones + i;
            M[(size_t)r * (size_t)N + (size_t)r] = -reg;
        }

        memcpy(K->LU_dense, K->K_orig, (size_t)N * (size_t)N * sizeof(double));
        return fx_lu_factor_f64(N, K->LU_dense, K->piv);
    }

    /* Sparse CSC assembly for N > 320 */
    int *rcnt = (int *)calloc((size_t)m, sizeof(int));
    for (int j = 0; j < n; ++j)
        for (int p = A_cptr[j]; p < A_cptr[j + 1]; ++p) rcnt[A_ridx[p]]++;

    /* Count nonzeros per column of K */
    K->cptr = (int *)malloc((size_t)(N + 1) * sizeof(int));
    K->cptr[0] = 0;
    for (int j = 0; j < n_lin; ++j) {
        K->cptr[j + 1] = K->cptr[j] + 1 + (A_cptr[j + 1] - A_cptr[j]);
    }
    for (int q = 0; q < n_cones; ++q) {
        int k = cdims[q], off = coff[q];
        for (int t = 0; t < k; ++t) {
            int j = off + t;
            K->cptr[j + 1] = K->cptr[j] + 2 + (A_cptr[j + 1] - A_cptr[j]);
        }
    }
    for (int q = 0; q < n_cones; ++q) {
        K->cptr[n + q + 1] = K->cptr[n + q] + cdims[q] + 1;
    }
    for (int i = 0; i < m; ++i) {
        K->cptr[n + n_cones + i + 1] = K->cptr[n + n_cones + i] + rcnt[i] + 1;
    }

    int nnz_k = K->cptr[N];
    K->ridx = (int *)malloc((size_t)nnz_k * sizeof(int));
    K->val  = (double *)malloc((size_t)nnz_k * sizeof(double));
    int *cur = (int *)malloc((size_t)N * sizeof(int));
    memcpy(cur, K->cptr, (size_t)N * sizeof(int));

    /* Fill cols 0..n_lin-1 */
    for (int j = 0; j < n_lin; ++j) {
        double d2 = nt->d_lin[j] * nt->d_lin[j];
        int p = cur[j]++;
        K->ridx[p] = j; K->val[p] = -(1.0 / d2) - reg;
        for (int ap = A_cptr[j]; ap < A_cptr[j + 1]; ++ap) {
            int r = A_ridx[ap];
            double v = A_val[ap];
            int p1 = cur[j]++;
            K->ridx[p1] = n + n_cones + r; K->val[p1] = v;
            int p2 = cur[n + n_cones + r]++;
            K->ridx[p2] = j; K->val[p2] = v;
        }
    }
    /* Fill cone cols & zeta cols */
    int pos = 0;
    const double s2 = 1.4142135623730950488;
    for (int q = 0; q < n_cones; ++q) {
        int k = cdims[q], off = coff[q];
        double inv_eta = 1.0 / nt->eta[q];
        double inv_e2  = inv_eta * inv_eta;
        const double *wb = nt->wbar + pos;
        int zcol = n + q;
        for (int t = 0; t < k; ++t) {
            int j = off + t;
            double diag = (t == 0 ? inv_e2 : -inv_e2) - reg;
            double ut   = (t == 0 ? -s2 : s2) * inv_eta * wb[t];
            int p1 = cur[j]++; K->ridx[p1] = j;    K->val[p1] = diag;
            int p2 = cur[j]++; K->ridx[p2] = zcol; K->val[p2] = ut;
            int pz = cur[zcol]++; K->ridx[pz] = j; K->val[pz] = ut;
            for (int ap = A_cptr[j]; ap < A_cptr[j + 1]; ++ap) {
                int r = A_ridx[ap];
                double v = A_val[ap];
                int pa = cur[j]++; K->ridx[pa] = n + n_cones + r; K->val[pa] = v;
                int pt = cur[n + n_cones + r]++; K->ridx[pt] = j; K->val[pt] = v;
            }
        }
        int pzd = cur[zcol]++; K->ridx[pzd] = zcol; K->val[pzd] = 1.0 + reg;
        pos += k;
    }
    for (int i = 0; i < m; ++i) {
        int col = n + n_cones + i;
        int p = cur[col]++;
        K->ridx[p] = col; K->val[p] = -reg;
    }
    free(cur); free(rcnt);

    int *id_basis = (int *)malloc((size_t)N * sizeof(int));
    for (int i = 0; i < N; ++i) id_basis[i] = i;
    int rc = fx_slu_f64_factor_basis(N, K->cptr, K->ridx, K->val, id_basis, &K->slu);
    free(id_basis);
    if (rc == FX_OK) K->slu_valid = 1;
    return rc;
}

/* Solve K * sol = rhs with 2 steps of iterative refinement */
static void fx_kkt_solve(const fx_kkt_f64_t *K, const double *rhs, double *sol, double *work) {
    int N = K->N;
    double *res  = work;
    double *dsol = work + N;
    double *wbuf = work + 2 * N;

    if (K->use_dense) {
        fx_lu_solve_f64(N, K->LU_dense, K->piv, rhs, sol);
        for (int ir = 0; ir < 2; ++ir) {
            for (int i = 0; i < N; ++i) {
                double acc = rhs[i];
                const double *row = K->K_orig + (size_t)i * (size_t)N;
                for (int j = 0; j < N; ++j) acc -= row[j] * sol[j];
                res[i] = acc;
            }
            fx_lu_solve_f64(N, K->LU_dense, K->piv, res, dsol);
            for (int i = 0; i < N; ++i) sol[i] += dsol[i];
        }
    } else {
        fx_slu_f64_solve(&K->slu, rhs, sol, wbuf);
        for (int ir = 0; ir < 2; ++ir) {
            memcpy(res, rhs, (size_t)N * sizeof(double));
            for (int j = 0; j < N; ++j) {
                double sj = sol[j];
                if (sj == 0.0) continue;
                for (int p = K->cptr[j]; p < K->cptr[j + 1]; ++p) {
                    res[K->ridx[p]] -= K->val[p] * sj;
                }
            }
            fx_slu_f64_solve(&K->slu, res, dsol, wbuf);
            for (int i = 0; i < N; ++i) sol[i] += dsol[i];
        }
    }
}

/* Main Native C11 Homogeneous Self-Dual Nesterov-Todd Mehrotra Predictor-Corrector IPM */
static void fx_socp_hsd_ipm(const fx_socp_prob_t *P, double cert_gap_tol, fx_ipm_res_t *R) {
    memset(R, 0, sizeof(*R));
    R->outcome = 3; /* STALL default */
    R->best_gap = 1e30;

    int m = P->m, n = P->n, n_lin = P->n_lin, n_cones = P->n_cones;
    const int *cdims = P->cone_dims, *coff = P->cone_off;
    int N = n + n_cones + m;
    int sum_cone_vars = n - n_lin;

    /* Mild cone-preserving row/RHS/obj scaling */
    double *dr = (double *)malloc((size_t)(m > 0 ? m : 1) * sizeof(double));
    double *row_max = (double *)calloc((size_t)(m > 0 ? m : 1), sizeof(double));
    for (int j = 0; j < n; ++j) {
        for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
            double av = fabs(P->val_d[p]);
            int r = P->ridx[p];
            if (av > row_max[r]) row_max[r] = av;
        }
    }
    for (int i = 0; i < m; ++i) {
        double rm = row_max[i];
        if (rm < 1e-8) rm = 1.0;
        if (rm > 1e8)  rm = 1e8;
        dr[i] = 1.0 / rm;
    }
    free(row_max);

    double *As_val = (double *)malloc((size_t)(P->nnz > 0 ? P->nnz : 1) * sizeof(double));
    for (int k = 0; k < P->nnz; ++k) As_val[k] = P->val_d[k] * dr[P->ridx[k]];

    double bnrm = 1.0, cnrm = 1.0;
    for (int i = 0; i < m; ++i) {
        double v = fabs(P->b_d[i] * dr[i]);
        if (v > bnrm) bnrm = v;
    }
    for (int j = 0; j < n; ++j) {
        double v = fabs(P->c_d[j]);
        if (v > cnrm) cnrm = v;
    }
    double sb = 1.0 / bnrm;
    double sc = 1.0 / cnrm;

    double *bs = (double *)malloc((size_t)(m > 0 ? m : 1) * sizeof(double));
    double *cs = (double *)malloc((size_t)n * sizeof(double));
    for (int i = 0; i < m; ++i) bs[i] = P->b_d[i] * dr[i] * sb;
    for (int j = 0; j < n; ++j) cs[j] = P->c_d[j] * sc;

    /* Initialize x = e_K, s = e_K, y = 0, tau = 1, kappa = 1 */
    double *x = (double *)calloc((size_t)n, sizeof(double));
    double *s = (double *)calloc((size_t)n, sizeof(double));
    double *y = (double *)calloc((size_t)(m > 0 ? m : 1), sizeof(double));
    for (int j = 0; j < n_lin; ++j) { x[j] = 1.0; s[j] = 1.0; }
    for (int q = 0; q < n_cones; ++q) { x[coff[q]] = 1.0; s[coff[q]] = 1.0; }
    double tau = 1.0, kappa = 1.0;

    int nu = n_lin + n_cones;

    /* Workspace allocations */
    fx_nt_scale_t nt;
    nt.d_lin = (double *)malloc((size_t)(n_lin > 0 ? n_lin : 1) * sizeof(double));
    nt.eta   = (double *)malloc((size_t)(n_cones > 0 ? n_cones : 1) * sizeof(double));
    nt.wbar  = (double *)malloc((size_t)(sum_cone_vars > 0 ? sum_cone_vars : 1) * sizeof(double));
    nt.vsqrt = (double *)malloc((size_t)(sum_cone_vars > 0 ? sum_cone_vars : 1) * sizeof(double));

    double *lam    = (double *)malloc((size_t)n * sizeof(double));
    double *rp     = (double *)malloc((size_t)(m > 0 ? m : 1) * sizeof(double));
    double *rd     = (double *)malloc((size_t)n * sizeof(double));
    double *rhs    = (double *)malloc((size_t)N * sizeof(double));
    double *sol1   = (double *)malloc((size_t)N * sizeof(double));
    double *sol2   = (double *)malloc((size_t)N * sizeof(double));
    double *kwork  = (double *)malloc((size_t)(3 * N + 8) * sizeof(double));
    double *rhs_s  = (double *)malloc((size_t)n * sizeof(double));
    double *Winv_r = (double *)malloc((size_t)n * sizeof(double));
    double *dx     = (double *)malloc((size_t)n * sizeof(double));
    double *dy     = (double *)malloc((size_t)(m > 0 ? m : 1) * sizeof(double));
    double *ds     = (double *)malloc((size_t)n * sizeof(double));
    double *dx_sc  = (double *)malloc((size_t)n * sizeof(double));
    double *ds_sc  = (double *)malloc((size_t)n * sizeof(double));
    double *meh_c  = (double *)malloc((size_t)n * sizeof(double));
    double *meh_v  = (double *)malloc((size_t)n * sizeof(double));
    double *best_stall_y = (double *)calloc((size_t)(m > 0 ? m : 1), sizeof(double));
    double  max_stall_ynrm = 0.0;

    double target_gap = (cert_gap_tol * 1e-3 < 1e-11) ? (cert_gap_tol * 1e-3) : 1e-11;
    if (target_gap < 1e-13) target_gap = 1e-13;
    double last_snap_gap = 1e30;

    int max_iters = 85;
    for (int iter = 0; iter < max_iters; ++iter) {
        R->iters = iter + 1;

        /* Compute scaled HSD residuals:
         * rp = bs * tau - As * x
         * rd = cs * tau - As^T * y - s
         * rg = bs^T y - cs^T x - kappa */
        for (int i = 0; i < m; ++i) rp[i] = bs[i] * tau;
        for (int j = 0; j < n; ++j) {
            double xj = x[j];
            for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
                rp[P->ridx[p]] -= As_val[p] * xj;
            }
        }
        double cx = 0.0, by = 0.0, xs = 0.0;
        for (int j = 0; j < n; ++j) {
            double aty = 0.0;
            for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) {
                aty += As_val[p] * y[P->ridx[p]];
            }
            rd[j] = cs[j] * tau - aty - s[j];
            cx += cs[j] * x[j];
            xs += x[j] * s[j];
        }
        for (int i = 0; i < m; ++i) by += bs[i] * y[i];
        double rg = by - cx - kappa;

        double mu = (xs + tau * kappa) / (double)(nu + 1);

        /* Check unscaled convergence / snapshots */
        if (tau > 1e-10) {
            double inv_tau = 1.0 / tau;
            double pobj = (cx * inv_tau) / (sb * sc);
            double dobj = (by * inv_tau) / (sb * sc);
            double gap  = fabs(pobj - dobj);
            double rel_gap = gap / (1.0 + fabs(pobj) + fabs(dobj));

            double rp_inf = 0.0, rd_inf = 0.0, b_inf = 1.0, c_inf = 1.0;
            for (int i = 0; i < m; ++i) {
                double e = fabs(rp[i] * inv_tau) / (dr[i] * sb);
                if (e > rp_inf) rp_inf = e;
                double bv = fabs(P->b_d[i]);
                if (bv > b_inf) b_inf = bv;
            }
            for (int j = 0; j < n; ++j) {
                double e = fabs(rd[j] * inv_tau) / sc;
                if (e > rd_inf) rd_inf = e;
                double cv = fabs(P->c_d[j]);
                if (cv > c_inf) c_inf = cv;
            }
            double pinf_rel = rp_inf / b_inf;
            double dinf_rel = rd_inf / c_inf;

            /* Track largest unscaled dual iterate for Slater-failure probing */
            double ynrm = 0.0;
            for (int i = 0; i < m; ++i) {
                double yu = (y[i] * inv_tau) * dr[i] / sc;
                if (fabs(yu) > ynrm) ynrm = fabs(yu);
            }
            if (ynrm > max_stall_ynrm) {
                max_stall_ynrm = ynrm;
                for (int i = 0; i < m; ++i) best_stall_y[i] = (y[i] * inv_tau) * dr[i] / sc;
            }

            /* Record snapshot when residuals are clean and gap is within certification band */
            if (pinf_rel < 1e-7 && dinf_rel < 1e-7 && rel_gap < (cert_gap_tol * 2.0 + 1e-5)) {
                int want_snap = (R->n_snaps == 0) ||
                                (rel_gap < last_snap_gap * 0.25) ||
                                (rel_gap <= target_gap);
                if (want_snap) {
                    int idx = (R->n_snaps < FX_SOCP_MAX_SNAPS) ? R->n_snaps++ : (FX_SOCP_MAX_SNAPS - 1);
                    if (R->snaps[idx].x) {
                        free(R->snaps[idx].x); free(R->snaps[idx].y); free(R->snaps[idx].s);
                    }
                    R->snaps[idx].x = (double *)malloc((size_t)n * sizeof(double));
                    R->snaps[idx].y = (double *)malloc((size_t)(m > 0 ? m : 1) * sizeof(double));
                    R->snaps[idx].s = (double *)malloc((size_t)n * sizeof(double));
                    for (int j = 0; j < n; ++j) {
                        R->snaps[idx].x[j] = (x[j] * inv_tau) / sb;
                        R->snaps[idx].s[j] = (s[j] * inv_tau) / sc;
                    }
                    for (int i = 0; i < m; ++i) {
                        R->snaps[idx].y[i] = (y[i] * inv_tau) * dr[i] / sc;
                    }
                    R->snaps[idx].rel_gap = rel_gap;
                    double mx = fx_cone_min_margin_f64(n_lin, n_cones, cdims, coff, R->snaps[idx].x);
                    double ms = fx_cone_min_margin_f64(n_lin, n_cones, cdims, coff, R->snaps[idx].s);
                    R->snaps[idx].min_margin = (mx < ms) ? mx : ms;
                    last_snap_gap = rel_gap;
                    if (rel_gap < R->best_gap) R->best_gap = rel_gap;
                }
            }

            if (pinf_rel < 1e-10 && dinf_rel < 1e-10 && rel_gap <= target_gap) {
                R->outcome = 0;
                break;
            }
        }

        /* Check primal / dual infeasibility certificates */
        if (tau < 1e-8 * (kappa + 1e-12) || (iter >= 8 && tau < 1e-9 && kappa > 1e-5)) {
            if (by > 1e-8) {
                /* Check ||-As^T y - s|| / by */
                double err = 0.0;
                for (int j = 0; j < n; ++j) {
                    double aty = 0.0;
                    for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) aty += As_val[p] * y[P->ridx[p]];
                    double e = fabs(-aty - s[j]);
                    if (e > err) err = e;
                }
                if (err / by < 1e-5) {
                    R->outcome = 1; /* PRIMAL INFEASIBLE */
                    R->ray_y = (double *)malloc((size_t)(m > 0 ? m : 1) * sizeof(double));
                    for (int i = 0; i < m; ++i) R->ray_y[i] = y[i] * dr[i] / by;
                    break;
                }
            }
            if (cx < -1e-8) {
                double err = 0.0;
                for (int i = 0; i < m; ++i) {
                    double ax = 0.0;
                    /* recompute As*x */
                    (void)ax;
                }
                for (int i = 0; i < m; ++i) {
                    double e = fabs(rp[i] - bs[i] * tau);
                    if (e > err) err = e;
                }
                if (err / (-cx) < 1e-5) {
                    R->outcome = 2; /* DUAL INFEASIBLE (UNBOUNDED) */
                    R->ray_x = (double *)malloc((size_t)n * sizeof(double));
                    for (int j = 0; j < n; ++j) R->ray_x[j] = x[j] / (-cx);
                    break;
                }
            }
        }

        /* Compute NT scaling */
        if (!fx_nt_compute(n_lin, n_cones, cdims, coff, x, s, &nt, lam)) {
            break;
        }

        /* Factor KKT matrix with progressive static regularization fallback */
        fx_kkt_f64_t K;
        double reg = 1e-13;
        int fac_ok = 0;
        for (int attempt = 0; attempt < 5; ++attempt) {
            if (fx_kkt_build_and_factor(m, n, n_lin, n_cones, cdims, coff,
                                        P->cptr, P->ridx, As_val, &nt, reg, &K) == FX_OK) {
                fac_ok = 1;
                break;
            }
            fx_kkt_f64_free(&K);
            reg *= 100.0;
        }
        if (!fac_ok) break;

        /* Pre-solve K * sol1 = [cs; 0; bs] */
        for (int j = 0; j < n; ++j) rhs[j] = cs[j];
        for (int q = 0; q < n_cones; ++q) rhs[n + q] = 0.0;
        for (int i = 0; i < m; ++i) rhs[n + n_cones + i] = bs[i];
        fx_kkt_solve(&K, rhs, sol1, kwork);

        double c1 = 0.0, b1 = 0.0;
        for (int j = 0; j < n; ++j) c1 += cs[j] * sol1[j];
        for (int i = 0; i < m; ++i) b1 += bs[i] * sol1[n + n_cones + i];
        double denom_tau = (c1 - b1) - kappa / tau;
        if (fabs(denom_tau) < 1e-30) {
            fx_kkt_f64_free(&K);
            break;
        }

        /* ---- AFFINE PREDICTOR STEP ---- */
        for (int j = 0; j < n; ++j) rhs_s[j] = -lam[j];
        fx_nt_apply_W(n_lin, n_cones, cdims, coff, &nt, 1, rhs_s, Winv_r);
        for (int j = 0; j < n; ++j) rhs[j] = rd[j] - Winv_r[j];
        for (int q = 0; q < n_cones; ++q) rhs[n + q] = 0.0;
        for (int i = 0; i < m; ++i) rhs[n + n_cones + i] = rp[i];
        fx_kkt_solve(&K, rhs, sol2, kwork);

        double c2 = 0.0, b2 = 0.0;
        for (int j = 0; j < n; ++j) c2 += cs[j] * sol2[j];
        for (int i = 0; i < m; ++i) b2 += bs[i] * sol2[n + n_cones + i];
        double d_kappa_aff = -tau * kappa;
        double dtau_aff = (rg - d_kappa_aff / tau - (c2 - b2)) / denom_tau;
        double dkap_aff = (d_kappa_aff - kappa * dtau_aff) / tau;
        for (int j = 0; j < n; ++j) dx[j] = sol2[j] + dtau_aff * sol1[j];
        for (int i = 0; i < m; ++i) dy[i] = sol2[n + n_cones + i] + dtau_aff * sol1[n + n_cones + i];
        fx_nt_apply_W(n_lin, n_cones, cdims, coff, &nt, 1, dx, dx_sc);
        for (int j = 0; j < n; ++j) ds_sc[j] = rhs_s[j] - dx_sc[j];
        fx_nt_apply_W(n_lin, n_cones, cdims, coff, &nt, 1, ds_sc, ds);

        double a_aff = fx_step_to_boundary(n_lin, n_cones, cdims, coff, x, dx);
        double a_s   = fx_step_to_boundary(n_lin, n_cones, cdims, coff, s, ds);
        if (a_s < a_aff) a_aff = a_s;
        if (dtau_aff < 0.0 && (-tau / dtau_aff) < a_aff) a_aff = -tau / dtau_aff;
        if (dkap_aff < 0.0 && (-kappa / dkap_aff) < a_aff) a_aff = -kappa / dkap_aff;
        if (a_aff < 0.0) a_aff = 0.0;
        if (a_aff > 1.0) a_aff = 1.0;

        double one_m_a = 1.0 - a_aff;
        double sigma = one_m_a * one_m_a * one_m_a;
        if (sigma < 1e-6) sigma = 1e-6;
        if (sigma > 0.999) sigma = 0.999;

        /* ---- COMBINED MEHROTRA CORRECTOR STEP ---- */
        fx_jprod(n_lin, n_cones, cdims, coff, dx_sc, ds_sc, meh_c);
        for (int j = 0; j < n; ++j) meh_v[j] = -meh_c[j];
        for (int j = 0; j < n_lin; ++j) meh_v[j] += sigma * mu;
        for (int q = 0; q < n_cones; ++q) meh_v[coff[q]] += sigma * mu;
        fx_jdiv(n_lin, n_cones, cdims, coff, lam, meh_v, rhs_s);
        for (int j = 0; j < n; ++j) rhs_s[j] -= lam[j];

        fx_nt_apply_W(n_lin, n_cones, cdims, coff, &nt, 1, rhs_s, Winv_r);
        double om_s = 1.0 - sigma;
        for (int j = 0; j < n; ++j) rhs[j] = om_s * rd[j] - Winv_r[j];
        for (int q = 0; q < n_cones; ++q) rhs[n + q] = 0.0;
        for (int i = 0; i < m; ++i) rhs[n + n_cones + i] = om_s * rp[i];
        fx_kkt_solve(&K, rhs, sol2, kwork);
        fx_kkt_f64_free(&K);

        c2 = 0.0; b2 = 0.0;
        for (int j = 0; j < n; ++j) c2 += cs[j] * sol2[j];
        for (int i = 0; i < m; ++i) b2 += bs[i] * sol2[n + n_cones + i];
        double d_kappa_cor = -tau * kappa - dtau_aff * dkap_aff + sigma * mu;
        double dtau = (om_s * rg - d_kappa_cor / tau - (c2 - b2)) / denom_tau;
        double dkap = (d_kappa_cor - kappa * dtau) / tau;
        for (int j = 0; j < n; ++j) dx[j] = sol2[j] + dtau * sol1[j];
        for (int i = 0; i < m; ++i) dy[i] = sol2[n + n_cones + i] + dtau * sol1[n + n_cones + i];
        fx_nt_apply_W(n_lin, n_cones, cdims, coff, &nt, 1, dx, dx_sc);
        for (int j = 0; j < n; ++j) ds_sc[j] = rhs_s[j] - dx_sc[j];
        fx_nt_apply_W(n_lin, n_cones, cdims, coff, &nt, 1, ds_sc, ds);

        double alpha = fx_step_to_boundary(n_lin, n_cones, cdims, coff, x, dx);
        double as2   = fx_step_to_boundary(n_lin, n_cones, cdims, coff, s, ds);
        if (as2 < alpha) alpha = as2;
        if (dtau < 0.0 && (-tau / dtau) < alpha) alpha = -tau / dtau;
        if (dkap < 0.0 && (-kappa / dkap) < alpha) alpha = -kappa / dkap;
        alpha *= 0.99;
        if (alpha > 1.0) alpha = 1.0;
        if (alpha < 1e-13) break;

        /* Strictly interior backtrack guard */
        for (int bt = 0; bt < 20; ++bt) {
            int ok = (tau + alpha * dtau > 0.0) && (kappa + alpha * dkap > 0.0);
            if (ok) {
                for (int j = 0; j < n; ++j) {
                    meh_v[j] = x[j] + alpha * dx[j];
                    meh_c[j] = s[j] + alpha * ds[j];
                }
                if (fx_cone_min_margin_f64(n_lin, n_cones, cdims, coff, meh_v) > 0.0 &&
                    fx_cone_min_margin_f64(n_lin, n_cones, cdims, coff, meh_c) > 0.0) {
                    break;
                }
            }
            alpha *= 0.5;
        }
        if (alpha < 1e-14) break;

        for (int j = 0; j < n; ++j) { x[j] += alpha * dx[j]; s[j] += alpha * ds[j]; }
        for (int i = 0; i < m; ++i) y[i] += alpha * dy[i];
        tau += alpha * dtau;
        kappa += alpha * dkap;
    }

    if (R->outcome == 3 && R->n_snaps > 0 && R->best_gap <= cert_gap_tol) {
        R->outcome = 0;
    }

    /* Fixed-mu Pure Feasibility-Restoration Polish on the best optimal snapshot:
     * Drives ||b - A x|| and ||c - A^T y - s|| down to ~1e-15 while keeping
     * interior cone margins at ~mu_target (1e-9..0.05*tol) >> 1e-15 so exact
     * rational projection in Q stays strictly interior with huge safety margin! */
    if (R->outcome == 0 && R->n_snaps > 0) {
        int base_idx = R->n_snaps - 1;
        double mu_levels[2];
        double base_pobj = 0.0;
        for (int j = 0; j < n; ++j) base_pobj += P->c_d[j] * R->snaps[base_idx].x[j];
        double obj_scale = 1.0 + fabs(base_pobj);
        double scaled_factor = (sb * sc) / (double)(nu > 0 ? nu : 1);
        mu_levels[0] = 0.04 * cert_gap_tol * obj_scale * scaled_factor;
        mu_levels[1] = 1e-9 * obj_scale * scaled_factor;
        if (mu_levels[1] > 0.25 * mu_levels[0]) mu_levels[1] = 0.25 * mu_levels[0];

        for (int lv = 0; lv < 2; ++lv) {
            double mu_t = mu_levels[lv];
            if (mu_t <= 1e-16) continue;
            /* Load scaled starting point from base_idx */
            for (int j = 0; j < n; ++j) {
                x[j] = R->snaps[base_idx].x[j] * sb;
                s[j] = R->snaps[base_idx].s[j] * sc;
            }
            for (int i = 0; i < m; ++i) {
                y[i] = R->snaps[base_idx].y[i] * sc / dr[i];
            }
            int polish_ok = 1;
            for (int pit = 0; pit < 6; ++pit) {
                for (int i = 0; i < m; ++i) rp[i] = bs[i];
                for (int j = 0; j < n; ++j) {
                    double xj = x[j];
                    for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) rp[P->ridx[p]] -= As_val[p] * xj;
                }
                for (int j = 0; j < n; ++j) {
                    double aty = 0.0;
                    for (int p = P->cptr[j]; p < P->cptr[j + 1]; ++p) aty += As_val[p] * y[P->ridx[p]];
                    rd[j] = cs[j] - aty - s[j];
                }
                if (!fx_nt_compute(n_lin, n_cones, cdims, coff, x, s, &nt, lam)) {
                    polish_ok = 0; break;
                }
                fx_kkt_f64_t Kp;
                double preg = 1e-14;
                int pf_ok = 0;
                for (int att = 0; att < 4; ++att) {
                    if (fx_kkt_build_and_factor(m, n, n_lin, n_cones, cdims, coff,
                                                P->cptr, P->ridx, As_val, &nt, preg, &Kp) == FX_OK) {
                        pf_ok = 1; break;
                    }
                    fx_kkt_f64_free(&Kp);
                    preg *= 100.0;
                }
                if (!pf_ok) { polish_ok = 0; break; }

                /* rhs_s = lam^{-1} o (mu_t * e) - lam */
                for (int j = 0; j < n; ++j) meh_v[j] = 0.0;
                for (int j = 0; j < n_lin; ++j) meh_v[j] = mu_t;
                for (int q = 0; q < n_cones; ++q) meh_v[coff[q]] = mu_t;
                fx_jdiv(n_lin, n_cones, cdims, coff, lam, meh_v, rhs_s);
                for (int j = 0; j < n; ++j) rhs_s[j] -= lam[j];

                fx_nt_apply_W(n_lin, n_cones, cdims, coff, &nt, 1, rhs_s, Winv_r);
                for (int j = 0; j < n; ++j) rhs[j] = rd[j] - Winv_r[j];
                for (int q = 0; q < n_cones; ++q) rhs[n + q] = 0.0;
                for (int i = 0; i < m; ++i) rhs[n + n_cones + i] = rp[i];
                fx_kkt_solve(&Kp, rhs, sol2, kwork);
                fx_kkt_f64_free(&Kp);

                for (int j = 0; j < n; ++j) dx[j] = sol2[j];
                for (int i = 0; i < m; ++i) dy[i] = sol2[n + n_cones + i];
                fx_nt_apply_W(n_lin, n_cones, cdims, coff, &nt, 1, dx, dx_sc);
                for (int j = 0; j < n; ++j) ds_sc[j] = rhs_s[j] - dx_sc[j];
                fx_nt_apply_W(n_lin, n_cones, cdims, coff, &nt, 1, ds_sc, ds);

                double ap = fx_step_to_boundary(n_lin, n_cones, cdims, coff, x, dx);
                double ad = fx_step_to_boundary(n_lin, n_cones, cdims, coff, s, ds);
                double a_step = (ap < ad) ? ap : ad;
                a_step = (a_step >= 1.0) ? 1.0 : (0.95 * a_step);
                if (a_step < 1e-12) break;
                for (int bt = 0; bt < 16; ++bt) {
                    for (int j = 0; j < n; ++j) {
                        meh_v[j] = x[j] + a_step * dx[j];
                        meh_c[j] = s[j] + a_step * ds[j];
                    }
                    if (fx_cone_min_margin_f64(n_lin, n_cones, cdims, coff, meh_v) > 0.0 &&
                        fx_cone_min_margin_f64(n_lin, n_cones, cdims, coff, meh_c) > 0.0) break;
                    a_step *= 0.5;
                }
                for (int j = 0; j < n; ++j) { x[j] += a_step * dx[j]; s[j] += a_step * ds[j]; }
                for (int i = 0; i < m; ++i) y[i] += a_step * dy[i];
            }
            if (polish_ok) {
                /* Append polished snapshot (if full, shift older snaps left so polished snaps are last/first-tried) */
                int slot;
                if (R->n_snaps < FX_SOCP_MAX_SNAPS) {
                    slot = R->n_snaps++;
                } else {
                    free(R->snaps[0].x); free(R->snaps[0].y); free(R->snaps[0].s);
                    memmove(&R->snaps[0], &R->snaps[1], (size_t)(FX_SOCP_MAX_SNAPS - 1) * sizeof(fx_socp_snap_t));
                    slot = FX_SOCP_MAX_SNAPS - 1;
                    base_idx = (base_idx > 0) ? (base_idx - 1) : 0;
                }
                R->snaps[slot].x = (double *)malloc((size_t)n * sizeof(double));
                R->snaps[slot].y = (double *)malloc((size_t)(m > 0 ? m : 1) * sizeof(double));
                R->snaps[slot].s = (double *)malloc((size_t)n * sizeof(double));
                for (int j = 0; j < n; ++j) {
                    R->snaps[slot].x[j] = x[j] / sb;
                    R->snaps[slot].s[j] = s[j] / sc;
                }
                for (int i = 0; i < m; ++i) {
                    R->snaps[slot].y[i] = y[i] * dr[i] / sc;
                }
                R->snaps[slot].rel_gap = mu_t / scaled_factor / obj_scale;
                double mx = fx_cone_min_margin_f64(n_lin, n_cones, cdims, coff, R->snaps[slot].x);
                double ms = fx_cone_min_margin_f64(n_lin, n_cones, cdims, coff, R->snaps[slot].s);
                R->snaps[slot].min_margin = (mx < ms) ? mx : ms;
            }
        }
    }

    if (R->outcome == 3 && max_stall_ynrm > 1.0 && m > 0) {
        R->ray_y = (double *)malloc((size_t)m * sizeof(double));
        for (int i = 0; i < m; ++i) R->ray_y[i] = best_stall_y[i] / max_stall_ynrm;
    }

    free(dr); free(As_val); free(bs); free(cs);
    free(x); free(s); free(y);
    free(nt.d_lin); free(nt.eta); free(nt.wbar); free(nt.vsqrt);
    free(lam); free(rp); free(rd); free(rhs); free(sol1); free(sol2);
    free(kwork); free(rhs_s); free(Winv_r); free(dx); free(dy); free(ds);
    free(dx_sc); free(ds_sc); free(meh_c); free(meh_v); free(best_stall_y);
}

/* ============================================================================
 * 4. Exact Rational Projection & Conic Verification
 * ========================================================================== */

typedef struct {
    int    idx;
    double score;
} fx_col_rank_t;

static int fx_cmp_col_rank_desc(const void *a, const void *b) {
    double da = ((const fx_col_rank_t *)a)->score;
    double db = ((const fx_col_rank_t *)b)->score;
    return (da < db) ? 1 : (da > db ? -1 : 0);
}

/* Exact rational solve A_B * dx_B = r_q using 61-bit M61 Sparse Dixon + dense Gauss fallback */
static int fx_socp_solve_basis_mpq(
    const fx_socp_prob_t *P, const int *B, const mpq_t *r_q, mpq_t *dxB_out)
{
    int m = P->m;
    if (m == 0) return FX_OK;

    /* Assemble CSC of A_B */
    int *ab_cptr = (int *)malloc((size_t)(m + 1) * sizeof(int));
    int nnz_b = 0;
    ab_cptr[0] = 0;
    for (int k = 0; k < m; ++k) {
        int col = B[k];
        nnz_b += (P->cptr[col + 1] - P->cptr[col]);
        ab_cptr[k + 1] = nnz_b;
    }
    int *ab_ridx = (int *)malloc((size_t)(nnz_b > 0 ? nnz_b : 1) * sizeof(int));
    mpq_t *ab_val = fx_mpq_alloc((size_t)(nnz_b > 0 ? nnz_b : 1));
    int pos = 0;
    for (int k = 0; k < m; ++k) {
        int col = B[k];
        for (int p = P->cptr[col]; p < P->cptr[col + 1]; ++p) {
            ab_ridx[pos] = P->ridx[p];
            mpq_set(ab_val[pos], P->val_q[p]);
            pos++;
        }
    }

    int rc = fx_mpq_solve_dixon_sparse_pair(m, ab_cptr, ab_ridx, ab_val, r_q, NULL, dxB_out, NULL);
    free(ab_cptr); free(ab_ridx);
    fx_mpq_free(ab_val, (size_t)(nnz_b > 0 ? nnz_b : 1));

    if (rc != FX_OK && m <= 120) {
        /* Dense exact Gaussian fallback */
        mpq_t *Ad = fx_mpq_alloc((size_t)m * (size_t)m);
        for (int k = 0; k < m; ++k) {
            int col = B[k];
            for (int p = P->cptr[col]; p < P->cptr[col + 1]; ++p) {
                mpq_set(Ad[(size_t)P->ridx[p] * (size_t)m + (size_t)k], P->val_q[p]);
            }
        }
        rc = fx_mpq_solve_gauss(m, Ad, r_q, dxB_out);
        fx_mpq_free(Ad, (size_t)m * (size_t)m);
    }
    return rc;
}

/* Try to certify a float64 snapshot (x_d, y_d) on reduced problem P in exact Q!
 * If require_strict_lin == 1, requires s_q[j] > 0 strictly on linear vars (for FR dual lifting). */
static int fx_socp_try_certify_snap(
    const fx_socp_prob_t *P, const fx_socp_snap_t *snap,
    double cert_gap_tol, int require_strict_lin,
    mpq_t *x_q_out, mpq_t *y_q_out, mpq_t *s_q_out,
    mpq_t pobj_out, mpq_t dobj_out, double *gap_out)
{
    int m = P->m, n = P->n;

    /* 1. Build exact y_q from snap->y & compute exact s_q = c - A^T y */
    for (int i = 0; i < m; ++i) mpq_set_d(y_q_out[i], snap->y[i]);
    fx_socp_ATy_mpq(P, y_q_out, s_q_out);
    for (int j = 0; j < n; ++j) mpq_sub(s_q_out[j], P->c_q[j], s_q_out[j]);

    if (!fx_socp_in_cone_mpq(P, s_q_out, NULL, NULL)) return 0;
    if (require_strict_lin) {
        for (int j = 0; j < P->n_lin; ++j) {
            if (mpq_sgn(s_q_out[j]) <= 0) return 0;
        }
    }

    /* 2. Build exact x_0 from snap->x */
    for (int j = 0; j < n; ++j) {
        double v = snap->x[j];
        if (j < P->n_lin && v < 0.0) v = 0.0;
        mpq_set_d(x_q_out[j], v);
    }

    /* 3. Exact affine projection A x == b via most-interior column basis B */
    if (m > 0) {
        fx_col_rank_t *ranks = (fx_col_rank_t *)malloc((size_t)n * sizeof(fx_col_rank_t));
        for (int j = 0; j < P->n_lin; ++j) {
            ranks[j].idx = j;
            ranks[j].score = snap->x[j];
        }
        for (int q = 0; q < P->n_cones; ++q) {
            int k = P->cone_dims[q], off = P->cone_off[q];
            double u2 = 0.0;
            for (int t = 1; t < k; ++t) u2 += snap->x[off + t] * snap->x[off + t];
            double marg = snap->x[off] - sqrt(u2);
            /* Slightly prefer t_q (offset 0) since nudging t_q up stays interior */
            ranks[off].idx = off;
            ranks[off].score = marg * 1.05 + 1e-15;
            for (int t = 1; t < k; ++t) {
                ranks[off + t].idx = off + t;
                ranks[off + t].score = marg;
            }
        }
        qsort(ranks, (size_t)n, sizeof(fx_col_rank_t), fx_cmp_col_rank_desc);
        int *order = (int *)malloc((size_t)n * sizeof(int));
        for (int j = 0; j < n; ++j) order[j] = ranks[j].idx;
        free(ranks);

        int *B = (int *)malloc((size_t)m * sizeof(int));
        int b_rc = fx_select_independent_basis_sparse_f64(m, n, P->cptr, P->ridx, P->val_d, order, B);
        free(order);
        if (b_rc != FX_OK) {
            free(B);
            return 0;
        }

        mpq_t *ax = fx_mpq_alloc((size_t)m);
        mpq_t *rq = fx_mpq_alloc((size_t)m);
        mpq_t *dxB = fx_mpq_alloc((size_t)m);
        fx_socp_Ax_mpq(P, x_q_out, ax);
        for (int i = 0; i < m; ++i) mpq_sub(rq[i], P->b_q[i], ax[i]);

        int s_rc = fx_socp_solve_basis_mpq(P, B, rq, dxB);
        if (s_rc == FX_OK) {
            for (int i = 0; i < m; ++i) mpq_add(x_q_out[B[i]], x_q_out[B[i]], dxB[i]);
        }
        free(B);
        fx_mpq_free(ax, (size_t)m);
        fx_mpq_free(rq, (size_t)m);
        fx_mpq_free(dxB, (size_t)m);
        if (s_rc != FX_OK) return 0;
    }

    /* 4. Exact quadratic cone check on x_q */
    if (!fx_socp_in_cone_mpq(P, x_q_out, NULL, NULL)) return 0;

    /* 5. Exact objective & weak duality gap check */
    fx_mpq_dot(n, P->c_q, x_q_out, pobj_out);
    fx_mpq_dot(m, P->b_q, y_q_out, dobj_out);

    mpq_t gap_q; mpq_init(gap_q);
    mpq_sub(gap_q, pobj_out, dobj_out);
    int gap_sgn = mpq_sgn(gap_q);
    double gap_d = mpq_get_d(gap_q);
    double pobj_d = fabs(mpq_get_d(pobj_out));
    mpq_clear(gap_q);

    if (gap_sgn < 0) return 0; /* impossible if exact Ax=b and A^Ty+s=c, safety check */
    double rel_gap = gap_d / (1.0 + pobj_d);
    if (rel_gap > cert_gap_tol) return 0;

    if (gap_out) *gap_out = gap_d;
    return 1;
}

/* Final independent exact check against the ORIGINAL problem P_orig */
static int fx_socp_final_verify_orig(
    const fx_socp_prob_t *P_orig, double cert_gap_tol,
    const mpq_t *x, const mpq_t *y, mpq_t *s_out,
    mpq_t pobj_out, mpq_t dobj_out, double *gap_out)
{
    int m = P_orig->m, n = P_orig->n;
    /* 1. Ax == b exact */
    mpq_t *ax = fx_mpq_alloc((size_t)(m > 0 ? m : 1));
    fx_socp_Ax_mpq(P_orig, x, ax);
    for (int i = 0; i < m; ++i) {
        if (mpq_cmp(ax[i], P_orig->b_q[i]) != 0) {
            fx_mpq_free(ax, (size_t)(m > 0 ? m : 1));
            return 0;
        }
    }
    fx_mpq_free(ax, (size_t)(m > 0 ? m : 1));

    /* 2. x in K exact */
    if (!fx_socp_in_cone_mpq(P_orig, x, NULL, NULL)) return 0;

    /* 3. s = c - A^T y exact & s in K exact */
    fx_socp_ATy_mpq(P_orig, y, s_out);
    for (int j = 0; j < n; ++j) mpq_sub(s_out[j], P_orig->c_q[j], s_out[j]);
    if (!fx_socp_in_cone_mpq(P_orig, s_out, NULL, NULL)) return 0;

    /* 4. gap = c^T x - b^T y >= 0 and rel_gap <= cert_gap_tol */
    fx_mpq_dot(n, P_orig->c_q, x, pobj_out);
    fx_mpq_dot(m, P_orig->b_q, y, dobj_out);
    mpq_t gq; mpq_init(gq);
    mpq_sub(gq, pobj_out, dobj_out);
    if (mpq_sgn(gq) < 0) { mpq_clear(gq); return 0; }
    double gd = mpq_get_d(gq);
    mpq_clear(gq);
    double rel = gd / (1.0 + fabs(mpq_get_d(pobj_out)));
    if (rel > cert_gap_tol) return 0;
    if (gap_out) *gap_out = gd;
    return 1;
}

/* ============================================================================
 * 5. Public API Entrypoint: fx_solve_socp_str
 * ========================================================================== */

FX_API int fx_solve_socp_str(
    int m, int n,
    int n_lin,
    int n_cones, const int *cone_dims,
    int a_nnz, const int *a_row, const int *a_col, const char *const *a_val_str,
    const char *const *b_str,
    const char *const *c_str,
    double cert_gap_tol,
    char **x_str_out,
    char **y_str_out,
    char **s_str_out,
    char **pobj_str_out,
    char **dobj_str_out,
    fx_socp_stats_t *stats)
{
    double t_start = fx_now_ms();
    if (stats) memset(stats, 0, sizeof(*stats));
    if (cert_gap_tol <= 0.0) cert_gap_tol = 1e-7;

    if (x_str_out) for (int j = 0; j < n; ++j) x_str_out[j] = NULL;
    if (y_str_out) for (int i = 0; i < m; ++i) y_str_out[i] = NULL;
    if (s_str_out) for (int j = 0; j < n; ++j) s_str_out[j] = NULL;
    if (pobj_str_out) *pobj_str_out = NULL;
    if (dobj_str_out) *dobj_str_out = NULL;

    fx_socp_prob_t P_orig, P_cur;
    int rc = fx_socp_build_from_coo(m, n, n_lin, n_cones, cone_dims,
                                    a_nnz, a_row, a_col, a_val_str, b_str, c_str, &P_orig);
    if (rc != FX_OK) {
        if (stats) { stats->status = rc; stats->elapsed_ms = fx_now_ms() - t_start; }
        return rc;
    }
    fx_socp_prob_copy(&P_orig, &P_cur);

    /* Chain of FR & row-prune steps */
    int max_steps = n + m + 32;
    fx_fr_step_t *steps = (fx_fr_step_t *)calloc((size_t)max_steps, sizeof(fx_fr_step_t));
    int n_steps = 0;
    int fr_rounds = 0, cones_zeroed = 0, cones_collapsed = 0;

    int final_status = FX_ERR_NO_CONVERGE;
    int certified = 0;
    double fr_ms = 0.0, ipm_ms = 0.0, exact_ms = 0.0;
    double cert_gap = 0.0;

    mpq_t *x_orig = fx_mpq_alloc((size_t)n);
    mpq_t *y_orig = fx_mpq_alloc((size_t)(m > 0 ? m : 1));
    mpq_t *s_orig = fx_mpq_alloc((size_t)n);
    mpq_t pobj_orig, dobj_orig;
    mpq_init(pobj_orig); mpq_init(dobj_orig);

    int total_ipm_iters = 0;

    /* Helper: lift a Farkas ray y_cur (length P_cur.m) backwards through all steps to P_orig */
    int outer_limit = n_cones + n_lin + 4;
    if (outer_limit > 40) outer_limit = 40;

    for (int outer = 0; outer < outer_limit; ++outer) {
        /* ---- PILLAR 1: Exact Facial Reduction & Row Pruning ---- */
        double t_fr0 = fx_now_ms();
        int hit_infeas = 0;
        mpq_t *y_fark_cur = NULL;

        for (int inner = 0; inner < 64 && n_steps + 2 < max_steps; ++inner) {
            /* 1a. Prune zero/redundant rows */
            if (P_cur.m > 0) {
                fx_socp_prob_t P_next;
                fx_fr_step_t st_row;
                mpq_t *yf = fx_mpq_alloc((size_t)P_cur.m);
                int prc = fx_socp_prune_rows_mpq(&P_cur, &P_next, &st_row, yf);
                if (prc == FX_ERR_INFEASIBLE) {
                    y_fark_cur = yf;
                    hit_infeas = 1;
                    break;
                }
                fx_mpq_free(yf, (size_t)P_cur.m);
                if (prc == 1) {
                    steps[n_steps++] = st_row;
                    fx_socp_prob_free(&P_cur);
                    P_cur = P_next;
                    continue;
                }
            }

            if (P_cur.n == 0 || P_cur.m == 0) break;

            /* 1b. Exact row & row-pair exposing-vector scan */
            mpq_t *v_cand = fx_mpq_alloc((size_t)P_cur.m);
            mpq_t *z_cand = fx_mpq_alloc((size_t)P_cur.n);
            mpq_t *yf     = fx_mpq_alloc((size_t)P_cur.m);
            int frc = fx_socp_scan_exposing_rows(&P_cur, v_cand, z_cand, yf);
            if (frc == FX_ERR_INFEASIBLE) {
                y_fark_cur = yf;
                hit_infeas = 1;
                fx_mpq_free(v_cand, (size_t)P_cur.m);
                fx_mpq_free(z_cand, (size_t)P_cur.n);
                break;
            }
            fx_mpq_free(yf, (size_t)P_cur.m);
            if (frc == 1) {
                fx_socp_prob_t P_next;
                fx_fr_step_t st_fr;
                int applied = fx_socp_apply_exposing_vec(&P_cur, v_cand, z_cand, &P_next, &st_fr);
                fx_mpq_free(v_cand, (size_t)P_cur.m);
                fx_mpq_free(z_cand, (size_t)P_cur.n);
                if (applied) {
                    fr_rounds++;
                    cones_zeroed += st_fr.cones_zeroed;
                    cones_collapsed += st_fr.cones_collapsed;
                    steps[n_steps++] = st_fr;
                    fx_socp_prob_free(&P_cur);
                    P_cur = P_next;
                    continue;
                }
            } else {
                fx_mpq_free(v_cand, (size_t)P_cur.m);
                fx_mpq_free(z_cand, (size_t)P_cur.n);
            }
            break;
        }
        fr_ms += fx_now_ms() - t_fr0;

        /* Handle immediate Farkas infeasibility from FR / row pruning */
        if (hit_infeas && y_fark_cur) {
            double t_ex0 = fx_now_ms();
            mpq_t *yc = y_fark_cur;
            int mc = P_cur.m;
            for (int k = n_steps - 1; k >= 0; --k) {
                int mb = steps[k].P_before.m;
                mpq_t *yb = fx_mpq_alloc((size_t)(mb > 0 ? mb : 1));
                fx_socp_lift_step(&steps[k], 1, NULL, yc, NULL, yb);
                fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                yc = yb; mc = mb;
            }
            for (int i = 0; i < m; ++i) mpq_set(y_orig[i], yc[i]);
            fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));

            /* Verify exact conic Farkas ray against untouched P_orig */
            fx_socp_ATy_mpq(&P_orig, y_orig, s_orig);
            for (int j = 0; j < n; ++j) mpq_neg(s_orig[j], s_orig[j]);
            fx_mpq_dot(m, P_orig.b_q, y_orig, dobj_orig);
            if (mpq_sgn(dobj_orig) > 0 && fx_socp_in_cone_mpq(&P_orig, s_orig, NULL, NULL)) {
                final_status = FX_ERR_INFEASIBLE;
                certified = 1;
            }
            exact_ms += fx_now_ms() - t_ex0;
            break;
        }

        /* Handle degenerate reduced problems: n == 0 or m == 0 */
        if (P_cur.n == 0) {
            double t_ex0 = fx_now_ms();
            /* All variables zeroed! Check if b_cur == 0 */
            int nz_b = -1;
            for (int i = 0; i < P_cur.m; ++i) {
                if (mpq_sgn(P_cur.b_q[i]) != 0) { nz_b = i; break; }
            }
            if (nz_b >= 0) {
                mpq_t *yc = fx_mpq_alloc((size_t)P_cur.m);
                mpq_set_si(yc[nz_b], mpq_sgn(P_cur.b_q[nz_b]) > 0 ? 1 : -1, 1);
                int mc = P_cur.m;
                for (int k = n_steps - 1; k >= 0; --k) {
                    int mb = steps[k].P_before.m;
                    mpq_t *yb = fx_mpq_alloc((size_t)(mb > 0 ? mb : 1));
                    fx_socp_lift_step(&steps[k], 1, NULL, yc, NULL, yb);
                    fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                    yc = yb; mc = mb;
                }
                for (int i = 0; i < m; ++i) mpq_set(y_orig[i], yc[i]);
                fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                fx_socp_ATy_mpq(&P_orig, y_orig, s_orig);
                for (int j = 0; j < n; ++j) mpq_neg(s_orig[j], s_orig[j]);
                fx_mpq_dot(m, P_orig.b_q, y_orig, dobj_orig);
                if (mpq_sgn(dobj_orig) > 0 && fx_socp_in_cone_mpq(&P_orig, s_orig, NULL, NULL)) {
                    final_status = FX_ERR_INFEASIBLE;
                    certified = 1;
                }
            } else {
                /* Feasible with x_cur = empty (all zero!), y_cur = 0 lifted backwards */
                mpq_t *xc = fx_mpq_alloc(1);
                mpq_t *yc = fx_mpq_alloc((size_t)(P_cur.m > 0 ? P_cur.m : 1));
                int nc = 0, mc = P_cur.m;
                for (int k = n_steps - 1; k >= 0; --k) {
                    int nb = steps[k].P_before.n, mb = steps[k].P_before.m;
                    mpq_t *xb = fx_mpq_alloc((size_t)(nb > 0 ? nb : 1));
                    mpq_t *yb = fx_mpq_alloc((size_t)(mb > 0 ? mb : 1));
                    fx_socp_lift_step(&steps[k], 0, xc, yc, xb, yb);
                    fx_mpq_free(xc, (size_t)(nc > 0 ? nc : 1));
                    fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                    xc = xb; yc = yb; nc = nb; mc = mb;
                }
                for (int j = 0; j < n; ++j) mpq_set(x_orig[j], xc[j]);
                for (int i = 0; i < m; ++i) mpq_set(y_orig[i], yc[i]);
                fx_mpq_free(xc, (size_t)(nc > 0 ? nc : 1));
                fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                if (fx_socp_final_verify_orig(&P_orig, cert_gap_tol, x_orig, y_orig,
                                              s_orig, pobj_orig, dobj_orig, &cert_gap)) {
                    final_status = FX_OK;
                    certified = 1;
                }
            }
            exact_ms += fx_now_ms() - t_ex0;
            break;
        }

        if (P_cur.m == 0) {
            double t_ex0 = fx_now_ms();
            /* Unconstrained min c^T x s.t. x in K: optimal x=0 iff c in K! */
            if (fx_socp_in_cone_mpq(&P_cur, P_cur.c_q, NULL, NULL)) {
                mpq_t *xc = fx_mpq_alloc((size_t)P_cur.n);
                mpq_t *yc = fx_mpq_alloc(1);
                int nc = P_cur.n, mc = 0;
                for (int k = n_steps - 1; k >= 0; --k) {
                    int nb = steps[k].P_before.n, mb = steps[k].P_before.m;
                    mpq_t *xb = fx_mpq_alloc((size_t)(nb > 0 ? nb : 1));
                    mpq_t *yb = fx_mpq_alloc((size_t)(mb > 0 ? mb : 1));
                    fx_socp_lift_step(&steps[k], 0, xc, yc, xb, yb);
                    fx_mpq_free(xc, (size_t)(nc > 0 ? nc : 1));
                    fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                    xc = xb; yc = yb; nc = nb; mc = mb;
                }
                for (int j = 0; j < n; ++j) mpq_set(x_orig[j], xc[j]);
                for (int i = 0; i < m; ++i) mpq_set(y_orig[i], yc[i]);
                fx_mpq_free(xc, (size_t)(nc > 0 ? nc : 1));
                fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                if (fx_socp_final_verify_orig(&P_orig, cert_gap_tol, x_orig, y_orig,
                                              s_orig, pobj_orig, dobj_orig, &cert_gap)) {
                    final_status = FX_OK;
                    certified = 1;
                }
            } else {
                final_status = FX_ERR_UNBOUNDED;
            }
            exact_ms += fx_now_ms() - t_ex0;
            break;
        }

        /* ---- PILLAR 2: Native C11 HSD Nesterov-Todd Mehrotra IPM ---- */
        double t_ipm0 = fx_now_ms();
        fx_ipm_res_t ipm;
        fx_socp_hsd_ipm(&P_cur, cert_gap_tol, &ipm);
        total_ipm_iters += ipm.iters;
        ipm_ms += fx_now_ms() - t_ipm0;

        /* ---- PILLAR 3: Exact Rational GMP Conic Certification ---- */
        double t_ex0 = fx_now_ms();
        if (ipm.outcome == 0 && ipm.n_snaps > 0) {
            /* Try snapshots from sharpest (last) to most interior (first) */
            int req_strict = (fr_rounds > 0) ? 1 : 0;
            int pass_ok = 0;
            mpq_t *xc = fx_mpq_alloc((size_t)P_cur.n);
            mpq_t *yc = fx_mpq_alloc((size_t)P_cur.m);
            mpq_t *sc_tmp = fx_mpq_alloc((size_t)P_cur.n);
            mpq_t po_tmp, do_tmp;
            mpq_init(po_tmp); mpq_init(do_tmp);

            for (int si = ipm.n_snaps - 1; si >= 0; --si) {
                double g_tmp = 0.0;
                if (fx_socp_try_certify_snap(&P_cur, &ipm.snaps[si], cert_gap_tol, req_strict,
                                             xc, yc, sc_tmp, po_tmp, do_tmp, &g_tmp)) {
                    /* Lift backwards through all FR & row-prune steps */
                    mpq_t *xl = fx_mpq_alloc((size_t)P_cur.n);
                    mpq_t *yl = fx_mpq_alloc((size_t)P_cur.m);
                    for (int j = 0; j < P_cur.n; ++j) mpq_set(xl[j], xc[j]);
                    for (int i = 0; i < P_cur.m; ++i) mpq_set(yl[i], yc[i]);
                    int nl = P_cur.n, ml = P_cur.m;
                    int lift_all_ok = 1;
                    for (int k = n_steps - 1; k >= 0; --k) {
                        int nb = steps[k].P_before.n, mb = steps[k].P_before.m;
                        mpq_t *xb = fx_mpq_alloc((size_t)(nb > 0 ? nb : 1));
                        mpq_t *yb = fx_mpq_alloc((size_t)(mb > 0 ? mb : 1));
                        if (!fx_socp_lift_step(&steps[k], 0, xl, yl, xb, yb)) lift_all_ok = 0;
                        fx_mpq_free(xl, (size_t)(nl > 0 ? nl : 1));
                        fx_mpq_free(yl, (size_t)(ml > 0 ? ml : 1));
                        xl = xb; yl = yb; nl = nb; ml = mb;
                    }
                    if (lift_all_ok &&
                        fx_socp_final_verify_orig(&P_orig, cert_gap_tol, xl, yl,
                                                  s_orig, pobj_orig, dobj_orig, &cert_gap)) {
                        for (int j = 0; j < n; ++j) mpq_set(x_orig[j], xl[j]);
                        for (int i = 0; i < m; ++i) mpq_set(y_orig[i], yl[i]);
                        final_status = FX_OK;
                        certified = 1;
                        pass_ok = 1;
                    }
                    fx_mpq_free(xl, (size_t)(nl > 0 ? nl : 1));
                    fx_mpq_free(yl, (size_t)(ml > 0 ? ml : 1));
                    if (pass_ok) break;
                }
            }
            mpq_clear(po_tmp); mpq_clear(do_tmp);
            fx_mpq_free(xc, (size_t)P_cur.n);
            fx_mpq_free(yc, (size_t)P_cur.m);
            fx_mpq_free(sc_tmp, (size_t)P_cur.n);
            exact_ms += fx_now_ms() - t_ex0;
            fx_ipm_res_free(&ipm);
            if (pass_ok) break;
            /* If certification failed despite IPM OPT, stop to avoid infinite loop */
            break;
        }

        /* Handle IPM Primal Infeasibility -> exact rational conic Farkas verification! */
        if (ipm.outcome == 1 && ipm.ray_y) {
            mpq_t *yc = fx_mpq_alloc((size_t)P_cur.m);
            mpq_t *sc_tmp = fx_mpq_alloc((size_t)P_cur.n);
            mpq_t by_q; mpq_init(by_q);
            int fark_ok = 0;
            /* Try clean continued-fraction first, then exact IEEE double */
            for (int mode = 0; mode < 2 && !fark_ok; ++mode) {
                for (int i = 0; i < P_cur.m; ++i) {
                    if (mode == 0) fx_double_to_clean_mpq(ipm.ray_y[i], 1e-6, 1000000, yc[i]);
                    else mpq_set_d(yc[i], ipm.ray_y[i]);
                }
                fx_mpq_dot(P_cur.m, P_cur.b_q, yc, by_q);
                if (mpq_sgn(by_q) > 0) {
                    fx_socp_ATy_mpq(&P_cur, yc, sc_tmp);
                    for (int j = 0; j < P_cur.n; ++j) mpq_neg(sc_tmp[j], sc_tmp[j]);
                    if (fx_socp_in_cone_mpq(&P_cur, sc_tmp, NULL, NULL)) fark_ok = 1;
                }
            }
            mpq_clear(by_q);
            fx_mpq_free(sc_tmp, (size_t)P_cur.n);

            if (fark_ok) {
                int mc = P_cur.m;
                for (int k = n_steps - 1; k >= 0; --k) {
                    int mb = steps[k].P_before.m;
                    mpq_t *yb = fx_mpq_alloc((size_t)(mb > 0 ? mb : 1));
                    fx_socp_lift_step(&steps[k], 1, NULL, yc, NULL, yb);
                    fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                    yc = yb; mc = mb;
                }
                for (int i = 0; i < m; ++i) mpq_set(y_orig[i], yc[i]);
                fx_socp_ATy_mpq(&P_orig, y_orig, s_orig);
                for (int j = 0; j < n; ++j) mpq_neg(s_orig[j], s_orig[j]);
                fx_mpq_dot(m, P_orig.b_q, y_orig, dobj_orig);
                if (mpq_sgn(dobj_orig) > 0 && fx_socp_in_cone_mpq(&P_orig, s_orig, NULL, NULL)) {
                    final_status = FX_ERR_INFEASIBLE;
                    certified = 1;
                }
            }
            fx_mpq_free(yc, (size_t)(fark_ok ? (m > 0 ? m : 1) : P_cur.m));
            exact_ms += fx_now_ms() - t_ex0;
            fx_ipm_res_free(&ipm);
            break;
        }

        /* Handle IPM Dual Infeasibility (Unbounded) */
        if (ipm.outcome == 2 && ipm.ray_x) {
            final_status = FX_ERR_UNBOUNDED;
            exact_ms += fx_now_ms() - t_ex0;
            fx_ipm_res_free(&ipm);
            break;
        }

        /* Handle IPM Stall -> probe dual direction for hidden multi-row exposing vector! */
        int peeled_hidden = 0;
        if (ipm.ray_y && n_steps + 2 < max_steps) {
            int m_old = P_cur.m, n_old = P_cur.n;
            mpq_t *vc = fx_mpq_alloc((size_t)m_old);
            mpq_t *zc = fx_mpq_alloc((size_t)n_old);
            mpq_t *yf = fx_mpq_alloc((size_t)m_old);
            for (int sign = -1; sign <= 1 && !peeled_hidden; sign += 2) {
                for (int i = 0; i < m_old; ++i) {
                    fx_double_to_clean_mpq(sign * ipm.ray_y[i], 1e-4, 10000, vc[i]);
                }
                int trc = fx_socp_test_exposing_vec(&P_cur, vc, zc, yf);
                if (trc == 1) {
                    fx_socp_prob_t P_next;
                    fx_fr_step_t st_fr;
                    if (fx_socp_apply_exposing_vec(&P_cur, vc, zc, &P_next, &st_fr)) {
                        fr_rounds++;
                        cones_zeroed += st_fr.cones_zeroed;
                        cones_collapsed += st_fr.cones_collapsed;
                        steps[n_steps++] = st_fr;
                        fx_socp_prob_free(&P_cur);
                        P_cur = P_next;
                        peeled_hidden = 1;
                    }
                } else if (trc == FX_ERR_INFEASIBLE) {
                    int mc = m_old;
                    mpq_t *yc = fx_mpq_alloc((size_t)mc);
                    for (int i = 0; i < mc; ++i) mpq_set(yc[i], yf[i]);
                    for (int k = n_steps - 1; k >= 0; --k) {
                        int mb = steps[k].P_before.m;
                        mpq_t *yb = fx_mpq_alloc((size_t)(mb > 0 ? mb : 1));
                        fx_socp_lift_step(&steps[k], 1, NULL, yc, NULL, yb);
                        fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                        yc = yb; mc = mb;
                    }
                    for (int i = 0; i < m; ++i) mpq_set(y_orig[i], yc[i]);
                    fx_mpq_free(yc, (size_t)(mc > 0 ? mc : 1));
                    fx_socp_ATy_mpq(&P_orig, y_orig, s_orig);
                    for (int j = 0; j < n; ++j) mpq_neg(s_orig[j], s_orig[j]);
                    fx_mpq_dot(m, P_orig.b_q, y_orig, dobj_orig);
                    if (mpq_sgn(dobj_orig) > 0 && fx_socp_in_cone_mpq(&P_orig, s_orig, NULL, NULL)) {
                        final_status = FX_ERR_INFEASIBLE;
                        certified = 1;
                    }
                    peeled_hidden = -1;
                    break;
                }
            }
            fx_mpq_free(vc, (size_t)m_old);
            fx_mpq_free(zc, (size_t)n_old);
            fx_mpq_free(yf, (size_t)m_old);
        }
        exact_ms += fx_now_ms() - t_ex0;
        fx_ipm_res_free(&ipm);
        if (peeled_hidden != 1) break;
    }

    /* Export exact string witnesses */
    if (certified && final_status == FX_OK) {
        if (x_str_out) for (int j = 0; j < n; ++j) x_str_out[j] = fx_mpq_to_new_str(x_orig[j]);
        if (y_str_out) for (int i = 0; i < m; ++i) y_str_out[i] = fx_mpq_to_new_str(y_orig[i]);
        if (s_str_out) for (int j = 0; j < n; ++j) s_str_out[j] = fx_mpq_to_new_str(s_orig[j]);
        if (pobj_str_out) *pobj_str_out = fx_mpq_to_new_str(pobj_orig);
        if (dobj_str_out) *dobj_str_out = fx_mpq_to_new_str(dobj_orig);
    } else if (certified && final_status == FX_ERR_INFEASIBLE) {
        if (y_str_out) for (int i = 0; i < m; ++i) y_str_out[i] = fx_mpq_to_new_str(y_orig[i]);
        if (s_str_out) for (int j = 0; j < n; ++j) s_str_out[j] = fx_mpq_to_new_str(s_orig[j]);
        if (dobj_str_out) *dobj_str_out = fx_mpq_to_new_str(dobj_orig);
    }

    if (stats) {
        stats->status          = final_status;
        stats->certified_exact = certified;
        stats->fr_rounds       = fr_rounds;
        stats->cones_zeroed    = cones_zeroed;
        stats->cones_collapsed = cones_collapsed;
        stats->ipm_iters       = total_ipm_iters;
        stats->certified_gap   = cert_gap;
        stats->fr_ms           = fr_ms;
        stats->ipm_ms          = ipm_ms;
        stats->exact_ms        = exact_ms;
        stats->elapsed_ms      = fx_now_ms() - t_start;
    }

    for (int k = 0; k < n_steps; ++k) fx_fr_step_free(&steps[k]);
    free(steps);
    fx_socp_prob_free(&P_cur);
    fx_socp_prob_free(&P_orig);
    fx_mpq_free(x_orig, (size_t)n);
    fx_mpq_free(y_orig, (size_t)(m > 0 ? m : 1));
    fx_mpq_free(s_orig, (size_t)n);
    mpq_clear(pobj_orig); mpq_clear(dobj_orig);
    return final_status;
}
