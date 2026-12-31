import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The trace test on the complement of the constants, paper.tex lines 2078–2092. -/

namespace Six.TraceThreshold

/-- Sum the majorant `1/(2j) - 1/(2(j+1))` for `1/(4j²)` from `j=1` to `n`. -/
theorem threshold_sum (n : ℕ) :
    ∑ i : Fin n, 1 / (4 * ((i.val : ℝ) + 1) ^ 2) ≤
      1 / 2 - 1 / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    have h : 1 / (4 * ((n : ℝ) + 1) ^ 2) ≤
        1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((n : ℝ) + 1 + 1)) := by
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

/-- If the trace of the power exceeds one half, a whole initial segment of the
ordered spectrum meets the threshold determined by the length of that segment. -/
theorem select_prefix {n N : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hdec : Antitone v) (htrace : 1 / 2 < ∑ i, v i ^ N) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ ∀ i : Fin n, i.val < k →
      1 / (4 * (k : ℝ) ^ 2) ≤ v i ^ N := by
  have hex : ∃ j : Fin n, 1 / (4 * ((j.val : ℝ) + 1) ^ 2) ≤ v j ^ N := by
    by_contra! h
    apply htrace.not_ge
    calc
      ∑ i, v i ^ N ≤ ∑ i : Fin n, 1 / (4 * ((i.val : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun i _ => (h i).le
      _ ≤ _ := threshold_sum n
      _ ≤ 1 / 2 := sub_le_self _ (by positivity)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j.val + 1, Nat.succ_pos _, j.isLt, ?_⟩
  intro i hi
  rw [Nat.cast_succ]
  exact hj.trans (pow_le_pow_left₀ (hv j) (hdec (Nat.le_of_lt_succ hi)) N)

end Six.TraceThreshold
