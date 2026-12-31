import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Paper.tex, lines 2077–2086. The uniform law on sign sequences gives a
Chebyshev expansion for a monomial. Its truncation has controlled degree.
-/

namespace Six.TraceChebyshev

open Polynomial Polynomial.Chebyshev Finset

noncomputable section

/-- The displacement of a simple random walk on the integers. -/
def signSum {N : ℕ} (ω : Fin N → Bool) : ℤ :=
  ∑ i, if ω i then (1 : ℤ) else -1

private theorem sum_recurrence (f : ℤ → ℝ) (d : ℝ)
    (h : ∀ z, f (z + 1) + f (z - 1) = d * f z) (N : ℕ) :
    (∑ ω : Fin N → Bool, f (signSum ω)) = d ^ N * f 0 := by
  induction N with
  | zero => simp [signSum]
  | succ N ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)),
      Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
    calc
      _ = ∑ ω : Fin N → Bool, d * f (signSum ω) := by
        apply sum_congr rfl
        intro ω _
        change f (signSum (Fin.cons true ω)) + f (signSum (Fin.cons false ω)) = _
        simpa [signSum, Fin.sum_univ_succ, add_comm, sub_eq_add_neg] using h (signSum ω)
      _ = _ := by rw [← Finset.mul_sum, ih, pow_succ]; ring

private theorem sum_T (x : ℝ) (N : ℕ) :
    (∑ ω : Fin N → Bool, (T ℝ (signSum ω)).eval x) = (2 : ℝ) ^ N * x ^ N := by
  have h (z : ℤ) :
      (T ℝ (z + 1)).eval x + (T ℝ (z - 1)).eval x = (2 * x) * (T ℝ z).eval x := by
    rw [T_add_one]
    simp
  simpa [mul_pow] using sum_recurrence (fun z => (T ℝ z).eval x) (2 * x) h N

/-- Averaging the Chebyshev polynomial of the absolute endpoint over all
sign choices gives exactly the original monomial. -/
theorem pow_eq_mean_T (x : ℝ) (N : ℕ) :
    x ^ N = (∑ ω : Fin N → Bool, (T ℝ |signSum ω|).eval x) / (2 : ℝ) ^ N := by
  have habs (z : ℤ) : T ℝ |z| = T ℝ z := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, T_neg]
  simp_rw [habs]
  rw [sum_T, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

/-- Discard the terms with endpoint farther than D from the origin. -/
def approx (N D : ℕ) : ℝ[X] :=
  C ((2 : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Bool,
    if (signSum ω).natAbs ≤ D then T ℝ (signSum ω) else 0

theorem approx_natDegree_le (N D : ℕ) : (approx N D).natDegree ≤ D := by
  refine (natDegree_C_mul_le _ _).trans ?_
  apply natDegree_sum_le_of_forall_le
  intro ω _
  split
  · rwa [natDegree_T]
  · simp

private theorem sum_exp (t : ℝ) (N : ℕ) :
    (∑ ω : Fin N → Bool, Real.exp (t * signSum ω)) = (2 * Real.cosh t) ^ N := by
  have h (z : ℤ) :
      Real.exp (t * ((z + 1 : ℤ) : ℝ)) + Real.exp (t * ((z - 1 : ℤ) : ℝ)) =
        (2 * Real.cosh t) * Real.exp (t * z) := by
    rw [Int.cast_add, Int.cast_sub, Int.cast_one, mul_add, mul_sub, mul_one,
      Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.cosh_eq]
    ring
  simpa using sum_recurrence (fun z => Real.exp (t * z)) (2 * Real.cosh t) h N

private theorem term_error (D : ℕ) (z : ℤ) {x t : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t) :
    |(T ℝ z).eval x - (if z.natAbs ≤ D then T ℝ z else 0).eval x| ≤
      (Real.exp (t * z) + Real.exp (-t * z)) / Real.exp (t * D) := by
  split
  · rw [sub_self, abs_zero]
    positivity
  · rename_i h
    have hz : (D : ℝ) ≤ |(z : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast (le_of_not_ge h)
    rw [eval_zero, sub_zero]
    refine (abs_eval_T_real_le_one z hx).trans ((one_le_div (Real.exp_pos _)).mpr ?_)
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht)).trans ?_
    rcases le_total 0 (z : ℝ) with hs | hs
    · rw [abs_of_nonneg hs]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hs, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem approx_error_aux (N D : ℕ) {x t : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t) :
    |x ^ N - (approx N D).eval x| ≤ 2 * Real.exp (N * (t ^ 2 / 2) - t * D) := by
  have hmean : x ^ N = ((2 : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Bool, (T ℝ (signSum ω)).eval x := by
    rw [sum_T, inv_mul_cancel_left₀ (by positivity)]
  rw [hmean, approx, eval_mul, eval_C, eval_finsetSum, ← mul_sub, ← sum_sub_distrib,
    abs_mul, abs_of_pos (show 0 < ((2 : ℝ) ^ N)⁻¹ by positivity)]
  calc
    _ ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Bool,
          (Real.exp (t * signSum ω) + Real.exp (-t * signSum ω)) / Real.exp (t * D) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => term_error D (signSum ω) hx ht)
    _ = 2 * (Real.cosh t ^ N / Real.exp (t * D)) := by
      rw [← sum_div, sum_add_distrib, sum_exp, sum_exp, Real.cosh_neg, mul_pow]
      field_simp
      ring
    _ ≤ _ := by
      rw [Real.exp_sub, Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) N)
          (Real.exp_pos _).le) (by norm_num)

/-- Uniform approximation on the entire spectral interval with the
two-sided exponential tail of the simple random walk. -/
theorem approx_error {N : ℕ} (hN : 0 < N) (D : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |x ^ N - (approx N D).eval x| ≤ 2 * Real.exp (-((D : ℝ) ^ 2) / (2 * N)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : (N : ℝ) * (((D : ℝ) / N) ^ 2 / 2) - ((D : ℝ) / N) * D =
      -((D : ℝ) ^ 2) / (2 * N) := by
    field_simp
    ring
  rw [← he]
  exact approx_error_aux N D hx (by positivity)

/-- The degree chosen in the paper, with B standing for n log n. -/
def cutoff (N : ℕ) (B : ℝ) : ℕ := ⌈3 * Real.sqrt (N * B)⌉₊

theorem cutoff_error {N : ℕ} (hN : 0 < N) {B : ℝ} (hB : 0 ≤ B)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(approx N (cutoff N B)).eval x - x ^ N| ≤ 2 * Real.exp (-(9 * B / 2)) := by
  rw [abs_sub_comm]
  refine (approx_error hN (cutoff N B) (abs_le.mpr hx)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
  have h : 3 * Real.sqrt (N * B) ≤ (cutoff N B : ℝ) := Nat.le_ceil _
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  linarith

theorem cutoff_error_lt {B c : ℝ} (hc : 0 < c) (hcard : 4 * c < Real.exp (9 * B / 2)) :
    2 * Real.exp (-(9 * B / 2)) < 1 / (2 * c) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- The elementary size bound on a permutation group leaves enough room
for the two-sided exponential error at the chosen degree. -/
theorem card_lt {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ≤ (n : ℝ) ^ n) :
    4 * c < Real.exp (9 * ((n : ℝ) * Real.log n) / 2) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hB : 0 < (n : ℝ) * Real.log n := mul_pos hn₀ (Real.log_pos (by linarith))
  have hpow : (2 : ℝ) ≤ (n : ℝ) ^ n :=
    hn'.trans (le_self_pow₀ (by linarith) (by omega))
  have hsq : (4 : ℝ) ≤ ((n : ℝ) ^ n) ^ 2 := by nlinarith
  calc
    4 * c ≤ 4 * (n : ℝ) ^ n := by gcongr
    _ ≤ ((n : ℝ) ^ n) ^ 2 * (n : ℝ) ^ n := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = Real.exp (3 * ((n : ℝ) * Real.log n)) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log hn₀]
      ring
    _ < _ := Real.exp_lt_exp.mpr (by linarith)

end

end Six.TraceChebyshev
