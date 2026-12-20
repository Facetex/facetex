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

/* ============================================================================
 * ENGINE 4 (v3.0): Exact Rational Sparse Convex QP Solver & Certifier
 *   min  0.5 * x^T Q x + c^T x   s.t.   A x = b,   l <= x <= u
 *
 * Uses:
 *   1. Exact rational pivoted LDL^T / Gershgorin certificate that Q >= 0 (PSD)
 *   2. Exact Phase-I feasibility & Farkas infeasibility via fx_solve_lp_bounded_str
 *   3. Fast C11 float64 Proximal ADMM warm-starter (or caller warm_vstat_opt)
 *   4. 61-bit Mersenne M61 Sparse Markowitz Dixon KKT solve + exact rational
 *      Primal Active-Set repair -> zero-false-positive exact Q global KKT proof!
 * ========================================================================== */
typedef struct {
    int    status;
    int    certified_exact;   /* 1 iff exact Q-verified OPTIMAL / INFEASIBLE / UNBOUNDED */
    int    q_psd_certified;   /* 1 iff exact rational check proved Q >= 0 */
    int    q_rank;            /* exact rank of Q (or -1 if Gershgorin fast-certified) */
    int    admm_iters;        /* float64 ADMM warm-start iterations */
    int    exact_kkt_solves;  /* exact M61 Dixon / GMP KKT solves performed */
    int    n_active_bounds;   /* number of variables fixed at bounds in optimal face */
    double elapsed_ms;
    double warm_ms;
    double exact_ms;
} fx_qp_stats_t;

FX_API int fx_solve_qp_bounded_str(
    int m, int n,
    int q_nnz, const int *q_row, const int *q_col, const char *const *q_val_str, int q_is_upper,
    int a_nnz, const int *a_row, const int *a_col, const char *const *a_val_str,
    const char *const *b_str,
    const char *const *c_str,
    const char *const *lb_str,       /* NULL entry => -inf */
    const char *const *ub_str,       /* NULL entry => +inf */
    const int *warm_vstat_opt,       /* optional n-element active-set hint (FX_VSTAT_*) or NULL */
    int *vstat_out,                  /* optional n-element optimal active-set status */
    char **x_str_out,                /* n rational strings (OPTIMAL x* or UNBOUNDED x0) */
    char **y_str_out,                /* m rational strings (OPTIMAL dual y or INFEASIBLE Farkas ray) */
    char **z_str_out,                /* n rational strings (OPTIMAL bound dual z = Qx + c - A^T y) */
    char **ray_str_out,              /* n rational strings (UNBOUNDED ray r with Qr=0, Ar=0, c^Tr<0) */
    char **obj_str_out,              /* 1 rational string (exact optimal objective 0.5 x^T Q x + c^T x) */
    fx_qp_stats_t *stats);

/* ============================================================================
 * ENGINE 5 (v3.0): Exact Facial-Reduction Second-Order Cone Solver (SOCP)
 *   min c^T x   s.t.   A x = b,   x in R_+^{n_lin} x Q_{k_0} x ... x Q_{k_{r-1}}
 *
 * Uses:
 *   1. Iterative Lorentz-Cone Facial Reduction (peels zero faces & collapses
 *      exposed extreme rays Q_k -> R_+ to restore strict Slater interior!)
 *   2. Native C11 Homogeneous Self-Dual Nesterov-Todd Mehrotra Predictor-Corrector IPM
 *   3. Exact Rational GMP Certification:
 *      - Exact Ax == b, exact A^T y + s == c
 *      - Exact quadratic cone checks t_q >= 0, t_q^2 >= ||u_q||^2 in Q (zero sqrt error!)
 *      - Exact certified duality gap interval [b^T y, c^T x] in Q (or exact conic Farkas ray!)
 * ========================================================================== */
typedef struct {
    int    status;
    int    certified_exact;   /* 1 iff exact Q-verified feasible + gap <= tol, or exact conic Farkas */
    int    fr_rounds;         /* Facial reduction rounds performed */
    int    cones_zeroed;      /* Lorentz cones peeled to {0} */
    int    cones_collapsed;   /* Lorentz cones collapsed to 1D rays R_+ */
    int    ipm_iters;         /* Nesterov-Todd HSD IPM iterations */
    double certified_gap;     /* Exact rational upper bound (c^T x - b^T y) */
    double elapsed_ms;
    double fr_ms;
    double ipm_ms;
    double exact_ms;
} fx_socp_stats_t;

FX_API int fx_solve_socp_str(
    int m, int n,
    int n_lin,                       /* first n_lin vars are in R_+ */
    int n_cones, const int *cone_dims, /* remaining n - n_lin vars split into Lorentz cones Q_{k_q} (k_q >= 2) */
    int a_nnz, const int *a_row, const int *a_col, const char *const *a_val_str,
    const char *const *b_str,
    const char *const *c_str,
    double cert_gap_tol,             /* e.g. 1e-7: require exact rational (c^Tx - b^Ty)/(1+|c^Tx|) <= tol */
    char **x_str_out,                /* n exact rational strings (primal x in K) */
    char **y_str_out,                /* m exact rational strings (dual y or conic Farkas ray) */
    char **s_str_out,                /* n exact rational strings (dual slack s = c - A^T y in K) */
    char **pobj_str_out,             /* exact rational primal objective c^T x */
    char **dobj_str_out,             /* exact rational dual objective b^T y */
    fx_socp_stats_t *stats);

/* ============================================================================
 * ENGINE 6 (v4.2): Native C11+GMP Exact Zero-Square-Root SDP / Interval-SDP /
 *                  Polytope PSD-Exclusion Certifier
 *
 * Uses:
 *   1. Fraction-Free Symmetric Bareiss O(n^3) Pivoted Congruence LDL^T over Z
 *      (zero inner-loop GCDs, Markowitz min-degree + bitsize pivoting, automatic
 *      mpq_t fallback for ultra-wide prime LCMs) -> P^T X P = L diag(D) L^T or
 *      exact rational separation witness v^T X v < 0.
 *   2. Exact Rational Interval-Matrix Polytope PSD-Exclusion batch verifier:
 *      proves conv(U_k [S_lo^(k), S_hi^(k)]) cap S_+^d == empty via exact Q
 *      inner-product upper bounds max_k sup <W, S_k> < 0.
 * ========================================================================== */
#define FX_SDP_OK_PSD                 0
#define FX_SDP_FAIL_NEG_DIAG          1
#define FX_SDP_FAIL_OFFDIAG_ZERO_DIAG 2

typedef struct {
    int    status;           /* FX_OK (0) on valid execution, <0 on invalid arg / alloc */
    int    is_psd;           /* 1 iff X >= 0 in exact Q */
    int    is_pd;            /* 1 iff X > 0 in exact Q (is_psd && rank == n) */
    int    rank;             /* exact rank (when is_psd==1) or failure step k */
    int    used_bareiss;     /* 1 iff fraction-free Bareiss mpz_t ran, 0 iff mpq_t fallback */
    int    fail_reason;      /* FX_SDP_OK_PSD / NEG_DIAG / OFFDIAG_ZERO_DIAG */
    int    max_pivot_bits;   /* max(num_bits, den_bits) among positive pivots D[0..rank-1] */
    double elapsed_ms;
    double factor_ms;        /* core exact elimination time (ms) */
    double export_ms;        /* canonicalization + string export time (ms) */
} fx_sdp_ldl_stats_t;

FX_API int fx_sdp_certify_psd_ldl_str(
    int n,
    const char *const *X_upper_str, /* n*(n+1)/2 upper-triangular entries (i<=j, row-major) */
    int export_factors,             /* 1: populate perm_out, L_lower_str_out, D_str_out; 0: skip */
    int *perm_out,                  /* length n (may be NULL if !export_factors) */
    char **L_lower_str_out,         /* length n*(n-1)/2 strict lower L[i][j] (i>j, row-major) or NULL */
    char **D_str_out,               /* length n (D[0..n-1]) or NULL */
    char **witness_v_str_out,       /* length n (populated iff !is_psd), may be NULL */
    char **vXv_str_out,             /* 1 string (populated iff !is_psd), may be NULL */
    fx_sdp_ldl_stats_t *stats);

typedef struct {
    int    status;           /* FX_OK on valid execution */
    int    n_polytopes;      /* total polytopes checked */
    int    n_certified;      /* count certified strictly separated (max_hi < 0) */
    double elapsed_ms;
} fx_sdp_polytope_stats_t;

FX_API int fx_sdp_certify_polytope_excl_str(
    int d,
    int n_polytopes,
    int verts_per_poly,
    int witness_is_rank1,           /* 1: W_str has n_polytopes*d vectors w_b; 0: n_polytopes*U upper-tri W_b */
    const char *const *W_str,
    const char *const *S_lo_upper_str, /* n_polytopes * verts_per_poly * d*(d+1)/2 */
    const char *const *S_hi_upper_str, /* n_polytopes * verts_per_poly * d*(d+1)/2 */
    uint8_t *passed_out,            /* length n_polytopes: 1 iff max_hi < 0 */
    char **max_hi_str_out,          /* length n_polytopes: exact rational upper bound (or NULL) */
    fx_sdp_polytope_stats_t *stats);

/* ============================================================================
 * ENGINE 7 (v4.4): Native C11 Exact Finite-Field (F_p) Elimination,
 *                  Nullstellensatz Refutation & Binary Parity-Lock Engine
 *                  (Powers Coupled LP / SOS |><| Mod-p Hybrid Proof Engine)
 * ========================================================================== */
typedef struct {
    int    status;          /* FX_OK (0) on valid execution, <0 on invalid arg / alloc */
    int    is_infeasible;   /* 1 iff A x == b (mod p) has no solution over F_p */
    int    rank;            /* exact F_p rank of A */
    int    used_bitpack;    /* 1 iff 64-bit bit-packed XOR fast path ran (p == 2) */
    int    n_units;         /* count of deduced unit congruences x_j == v (mod p) */
    int    n_pairs;         /* (p == 2) count of deduced binary parity locks x_j + x_k == r (mod 2) */
    int    n_projected;     /* count of exported projected rows supported on [elim_prefix..n-1] */
    double elapsed_ms;      /* total wall-clock time (ms) */
} fx_modp_stats_t;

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
    fx_modp_stats_t *stats);

#ifdef __cplusplus
}
#endif

#endif /* FACETEX_H */
