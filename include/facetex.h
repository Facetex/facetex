#ifndef FACETEX_H
#define FACETEX_H

#include <stdint.h>
#include <stddef.h>
#include <gmp.h>

#ifdef _WIN32
  #ifdef FACETEX_BUILD_DLL
    #define FX_API __declspec(dllexport)
  #else
    #define FX_API __declspec(dllimport)
  #endif
#else
  #define FX_API
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * Status Codes
 * ========================================================================== */
#define FX_OK                 0
#define FX_ERR_INVALID_ARG   -1
#define FX_ERR_SINGULAR      -2
#define FX_ERR_NO_CONVERGE   -3
#define FX_ERR_INFEASIBLE    -4
#define FX_ERR_UNBOUNDED     -5
#define FX_ERR_STEP_LIMIT    -6
#define FX_ERR_ALLOC         -7

/* ============================================================================
 * Timing & Memory Helpers
 * ========================================================================== */
FX_API double fx_now_ms(void);
FX_API void   fx_free_str(char *s);
FX_API void   fx_free_str_array(char **arr, int n);

/* ============================================================================
 * Fast Dense Float64 Linear Algebra (AVX2-friendly row-major)
 * ========================================================================== */
int fx_lu_factor_f64(int n, double *A, int *piv);
void fx_lu_solve_f64(int n, const double *LU, const int *piv, const double *b, double *x);
int fx_solve_dense_f64(int n, const double *A, const double *b, double *x);
int fx_chol_factor_f64(int n, double *L);
void fx_chol_solve_f64(int n, const double *L, const double *b, double *x);

/* ============================================================================
 * Exact GMP Arbitrary-Precision Rational Linear Algebra
 * ========================================================================== */
mpq_t *fx_mpq_alloc(size_t count);
void   fx_mpq_free(mpq_t *arr, size_t count);
int    fx_mpq_set_from_str(mpq_t out, const char *s);
char  *fx_mpq_to_new_str(const mpq_t val);

/* Exact linear solve A x = b (dispatches n >= 12 to Dixon p-adic lifting + exact verify!) */
int  fx_mpq_solve_linear(int n, const mpq_t *A, const mpq_t *b, mpq_t *x);
int  fx_mpq_solve_gauss(int n, const mpq_t *A, const mpq_t *b, mpq_t *x);
int  fx_mpq_solve_dixon(int n, const mpq_t *A, const mpq_t *b, mpq_t *x);

/* Exact determinant of n x n matrix */
void fx_mpq_det(int n, const mpq_t *A, mpq_t det_out);

/* Exact infinity norms & rational-to-double scale normalization */
void fx_mpq_mat_inf_norm(int m, int n, const mpq_t *A, mpq_t norm_out);
void fx_mpq_vec_inf_norm(int n, const mpq_t *v, mpq_t norm_out);
int  fx_mpq_vec_normalize_f64(int n, const mpq_t *v, double *v_hat_f64, mpq_t scale_out);

/* Exact single-index Schur complement on pivot index p (reduces n -> n-1) */
int  fx_mpq_single_schur(int n, const mpq_t *M, const mpq_t *q, int p,
                         mpq_t *M_out, mpq_t *q_out);

/* Exact single-index row/col deletion on index p (reduces n -> n-1) */
void fx_mpq_delete_index(int n, const mpq_t *M, const mpq_t *q, int p,
                         mpq_t *M_out, mpq_t *q_out);

/* ============================================================================
 * ENGINE 1: Exact q-Independent P-Matrix LCP Solver (Paper 4)
 * ========================================================================== */
typedef struct {
    int    status;           /* FX_OK iff exact certified solution found */
    int    rounds;           /* Facial reduction rounds (<= n) */
    int    total_ipm_iters;  /* Total inner Newton steps */
    int    max_ipm_per_rd;   /* Max Newton steps in any single round */
    int    pivots_done;      /* Exact Schur eliminations */
    int    deletions_done;   /* Exact coordinate deletions */
    int    squaring_guesses; /* Guesses taken by unknown-condition wrapper */
    double elapsed_ms;       /* Total wall-clock time (ms) */
    double ipm_ms;           /* Time spent in float64 IPM probes (ms) */
    double exact_ms;         /* Time spent in exact GMP Schur & recovery (ms) */
} fx_plcp_stats_t;

/* Core exact GMP evaluator & zero-false-positive certificate */
int fx_plcp_eval_basis_mpq(int n, const mpq_t *M, const mpq_t *q,
                           const uint8_t *in_B, mpq_t *w_out, mpq_t *z_out,
                           int *is_certified_out);

/* C-level MPQ solver */
int fx_solve_plcp_mpq(int n, const mpq_t *M, const mpq_t *q,
                      double chi_ub, int max_probe_iters,
                      uint8_t *B_out, mpq_t *w_out, mpq_t *z_out,
                      fx_plcp_stats_t *stats);

int fx_solve_plcp_auto_mpq(int n, const mpq_t *M, const mpq_t *q,
                           uint8_t *B_out, mpq_t *w_out, mpq_t *z_out,
                           fx_plcp_stats_t *stats);

/* DLL/ctypes string-rational API for Python */
FX_API int fx_solve_plcp_str(int n, const char *const *M_str, const char *const *q_str,
                             double chi_ub, int auto_condition,
                             uint8_t *B_out, char **w_str_out, char **z_str_out,
                             fx_plcp_stats_t *stats);

/* Compiled C Baselines for P-LCP benchmarking */
typedef struct {
    int    status;
    int    certified_exact;  /* 1 iff exact GMP evaluation of returned basis is valid */
    int    iters_or_pivots;
    double elapsed_ms;
    double max_f64_err;
} fx_plcp_base_stats_t;

FX_API int fx_baseline_plcp_direct_ipm_str(int n, const char *const *M_str,
                                           const char *const *q_str,
                                           int max_iters, uint8_t *B_out,
                                           fx_plcp_base_stats_t *stats);

FX_API int fx_baseline_plcp_murty_str(int n, const char *const *M_str,
                                      const char *const *q_str,
                                      int max_pivots, uint8_t *B_out,
                                      fx_plcp_base_stats_t *stats);

FX_API int fx_baseline_plcp_lemke_str(int n, const char *const *M_str,
                                      const char *const *q_str,
                                      int max_pivots, uint8_t *B_out,
                                      fx_plcp_base_stats_t *stats);

/* ============================================================================
 * ENGINE 2: Exact Multi-Scale Rational LP Solver (Paper 2)
 *   min c^T x   s.t.  A x = b,  x >= 0   (A: m x n, full row rank m <= n)
 * ========================================================================== */
typedef struct {
    int    status;
    int    certified_exact;  /* 1 iff Ax=b, x>=0, A^Ty+s=c, s>=0, x^Ts=0 exact in Q */
    int    rounds;           /* Facial-peeling rounds */
    int    total_ipm_iters;  /* Total float64 IPM steps */
    int    cleanup_steps;    /* Basis-preserving clean-up steps */
    double elapsed_ms;
    double ipm_ms;
    double exact_ms;
} fx_lp_stats_t;

int fx_lp_eval_basis_mpq(int m, int n, const mpq_t *A, const mpq_t *b, const mpq_t *c,
                         const int *B_idx, mpq_t *x_out, mpq_t *y_out, mpq_t *s_out,
                         int *primal_ok, int *dual_ok);

int fx_solve_lp_mpq(int m, int n, const mpq_t *A, const mpq_t *b, const mpq_t *c,
                    int *B_out, mpq_t *x_out, mpq_t *y_out, mpq_t *s_out,
                    fx_lp_stats_t *stats);

FX_API int fx_solve_lp_str(int m, int n,
                           const char *const *A_str,
                           const char *const *b_str,
                           const char *const *c_str,
                           int *B_out, char **x_str_out, char **y_str_out,
                           char **obj_str_out, fx_lp_stats_t *stats);

/* ============================================================================
 * SPARSE ENGINE (v1.1 + v2.0):
 *   - 61-bit Mersenne M61 Sparse Markowitz LU & Sparse Dixon p-adic Lifting
 *   - True Sparse CSC/COO Exact LP + Sparse AMD-LDLT
 *   - Native Bounded-Variable LP (l <= x <= u) with Devex Steepest-Edge Simplex,
 *     Bound-Flipping, Exact Farkas Infeasibility & Exact Unboundedness Proofs!
 * ========================================================================== */

/* Variable basis status codes for Native Bounded LP */
#define FX_VSTAT_BASIC  0
#define FX_VSTAT_AT_LO  1
#define FX_VSTAT_AT_UP  2
#define FX_VSTAT_FIXED  3
#define FX_VSTAT_FREE   4

/* Solve A_B x_B = b (if xB_out != NULL) and/or A_B^T y = c_B (if y_out != NULL)
 * simultaneously via ONE 61-bit M61 Sparse Markowitz LU + Sparse Dixon lifting! */
int fx_mpq_solve_dixon_sparse_pair(int m,
                                   const int *AB_cptr, const int *AB_ridx, const mpq_t *AB_val,
                                   const mpq_t *b, const mpq_t *cB,
                                   mpq_t *xB_out, mpq_t *y_out);

/* Sparse COO/triplet Exact Standard-Form LP Solver (v1.1 compatible API) */
FX_API int fx_solve_lp_sparse_str(int m, int n, int nnz,
                                  const int *row_idx, const int *col_idx,
                                  const char *const *val_str,
                                  const char *const *b_str,
                                  const char *const *c_str,
                                  const int *warm_B_opt, /* optional m-element warm basis or NULL */
                                  int *B_out, char **x_str_out, char **y_str_out,
                                  char **obj_str_out, fx_lp_stats_t *stats);

/* Native Bounded-Variable Exact Sparse LP Solver (v2.0):
 *   min c^T x   s.t.   A x = b,   l <= x <= u
 * Returns:
 *   FX_OK             (0) : certified_exact=1, x_str_out, y_str_out, obj_str_out populated
 *   FX_ERR_INFEASIBLE (-4): certified_exact=1, y_str_out = exact Farkas dual ray!
 *   FX_ERR_UNBOUNDED  (-5): certified_exact=1, x_str_out = exact feasible x0, ray_str_out = recession ray r! */
FX_API int fx_solve_lp_bounded_str(int m, int n, int nnz,
                                   const int *row_idx, const int *col_idx,
                                   const char *const *val_str,
                                   const char *const *b_str,
                                   const char *const *c_str,
                                   const char *const *lb_str, /* NULL entry => -inf */
                                   const char *const *ub_str, /* NULL entry => +inf */
                                   const int *warm_B_opt,     /* optional m-element basic cols (-1 allowed) */
                                   const int *warm_vstat_opt, /* optional n-element FX_VSTAT_* (or NULL) */
                                   int *B_out, int *vstat_out,
                                   char **x_str_out, char **y_str_out,
                                   char **ray_str_out, char **obj_str_out,
                                   fx_lp_stats_t *stats);

/* ============================================================================
 * ENGINE 3: Exact Large-RHS Delta-Modular ILP Solver (Paper 3)
 *   min c^T x   s.t.  A x = b,  x in Z_+^n   (A in Z^{m x n}, b in Z^m)
 * ========================================================================== */
typedef struct {
    int     status;
    int     certified_exact; /* 1 iff Ax=b, x in Z_+^n, and globally optimal! */
    int64_t basis_det;       /* |det(A_B)| <= Delta */
    int     used_gomory_collapse; /* 1 iff exact group collapse certified optimum */
    int     dijkstra_pops;   /* Binary-heap pops in O(d Delta log Delta) group Dijkstra */
    int     lp_rounds;
    double  elapsed_ms;
    double  lp_ms;
    double  group_ms;
} fx_ilp_stats_t;

FX_API int fx_solve_ilp_delta_str(int m, int n,
                                  const char *const *A_str,
                                  const char *const *b_str,
                                  const char *const *c_str,
                                  char **x_str_out, char **obj_str_out,
                                  fx_ilp_stats_t *stats);

#ifdef __cplusplus
}
#endif

#endif /* FACETEX_H */
