import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalitiesPow

/-!
The common-vector test in paper.tex, lines 2099–2104.
The columns of the spectral weights, averaged over the chosen orthonormal
vectors, give a probability measure. One application of Jensen to this
measure combines the two averages in the proof.
-/

namespace Six.TraceJensen

open Finset

variable {n k M : ℕ}

/-- The power of the mean diagonal entry is at most the trace of the power
divided by the number of chosen vectors. Only the row and column sums of
the squared overlaps between the two orthonormal systems are used. -/
theorem mean_pow_le_trace (y : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (hk : 0 < k) (hy : ∀ j, 0 ≤ y j) (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, ∑ j, w i j = 1) (hcol : ∀ j, ∑ i, w i j ≤ 1) (M : ℕ) :
    ((∑ i, ∑ j, w i j * y j) / (k : ℝ)) ^ M ≤ (∑ j, y j ^ M) / (k : ℝ) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let a : Fin n → ℝ := fun j => (∑ i, w i j) / (k : ℝ)
  have ha : ∀ j ∈ univ, 0 ≤ a j :=
    fun j _ => div_nonneg (sum_nonneg fun i _ => hw i j) hk'.le
  have ha₁ : ∑ j, a j = 1 := by
    unfold a
    rw [← sum_div, sum_comm]
    simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hk'.ne'
  calc
    _ = (∑ j, a j * y j) ^ M := by
      rw [sum_comm]
      simp only [a, div_mul_eq_mul_div, sum_mul, ← sum_div]
    _ ≤ ∑ j, a j * y j ^ M :=
      Real.pow_arith_mean_le_arith_mean_pow univ a y ha ha₁ (fun j _ => hy j) M
    _ ≤ (∑ j, y j ^ M) / (k : ℝ) := by
      rw [sum_div]
      apply sum_le_sum
      intro j _
      unfold a
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (pow_nonneg (hy j) M) (hcol j)) hk'.le

/-- The half-trace threshold in the test of a second walk. -/
theorem mean_pow_le (y : Fin n → ℝ) (w : Fin k → Fin n → ℝ)
    (hk : 0 < k) (hy : ∀ j, 0 ≤ y j) (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, ∑ j, w i j = 1) (hcol : ∀ j, ∑ i, w i j ≤ 1)
    (htrace : ∑ j, y j ^ M ≤ 1 / 2) :
    ((∑ i, ∑ j, w i j * y j) / (k : ℝ)) ^ M ≤ 1 / (2 * (k : ℝ)) := by
  refine (mean_pow_le_trace y w hk hy hw hrow hcol M).trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right htrace (Nat.cast_nonneg k)

end Six.TraceJensen
