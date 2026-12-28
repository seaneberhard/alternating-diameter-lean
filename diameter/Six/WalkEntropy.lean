import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entropy from a collision trace, paper.tex lines 1819–1823.
We use natural logarithms. A row of the stochastic kernel is the distribution
of the image of one fixed tuple under the random walk. -/

noncomputable section
namespace Six.WalkEntropy

open Finset Real

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Shannon entropy in nats. A zero mass makes a zero contribution. -/
def H (p : α → ℝ) : ℝ := -(∑ x, p x * log (p x))

/-- Probability of equality in two independent draws. -/
def collision (p : α → ℝ) : ℝ := ∑ x, p x ^ 2

/-- Gibbs' inequality for a comparison measure of total mass at most C.
Only the support of p must have positive comparison mass. -/
theorem gibbs_bound {p q : α → ℝ} {C : ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1)
    (hq : ∀ v, 0 ≤ q v) (hs : ∀ v, 0 < p v → 0 < q v)
    (hC : 0 < C) (hsc : ∑ v, q v ≤ C) :
    H p - log C ≤ -(∑ v, p v * log (q v)) := by
  have hpt (v : α) :
      p v * log (q v) ≤ p v * log (p v) + p v * log C + q v / C - p v := by
    rcases (hp v).eq_or_lt with hz | hv
    · simpa [← hz] using div_nonneg (hq v) hC.le
    have hqc := div_pos (hs v hv) hC
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hqc hv)) hv.le
    rw [Real.log_div hqc.ne' hv.ne', Real.log_div (hs v hv).ne' hC.ne',
      mul_sub (p v) (_ / _) 1, mul_div_cancel₀ _ hv.ne'] at h
    linarith
  have h := Finset.sum_le_sum (s := univ) (fun v _ => hpt v)
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_mul, hp1] at h
  have h' : (∑ v, q v) / C ≤ 1 := (div_le_one hC).2 hsc
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at h h'
  unfold H
  linarith

theorem collision_pos {p : α → ℝ} (hp1 : ∑ v, p v = 1) :
    0 < collision p := by
  by_contra! h
  have hz (x : α) : p x = 0 := by
    have hs : p x ^ 2 ≤ collision p :=
      Finset.single_le_sum (f := fun v => p v ^ 2)
        (fun v _ => sq_nonneg (p v)) (mem_univ x)
    exact sq_eq_zero_iff.mp (le_antisymm (hs.trans h) (sq_nonneg _))
  simp [hz] at hp1

/-- The entropy of a row is at least its order-two Rényi entropy.
Apply Gibbs' inequality with the squared masses as comparison measure. -/
theorem row_bound {p : α → ℝ} (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) :
    -log (collision p) ≤ H p := by
  have h := gibbs_bound (q := fun v => p v ^ 2) hp hp1 (fun v => sq_nonneg _)
    (fun _ hv => pow_pos hv 2) (collision_pos hp1) le_rfl
  have hsum : (∑ v, p v * log (p v ^ 2)) = 2 * ∑ v, p v * log (p v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hsum] at h
  unfold H at *
  linarith

/-- Both inequalities of the entropy estimate for a random input tuple.
The kernel describes a fresh independent draw of the walk. -/
theorem weighted_row_pair {p : α → ℝ} {K : α → β → ℝ} {C : ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1)
    (hK : ∀ v w, 0 ≤ K v w) (hK1 : ∀ v, ∑ w, K v w = 1)
    (hC : 0 < C) (htrace : ∑ v, collision (K v) ≤ C) :
    H p - log C ≤ -(∑ v, p v * log (collision (K v))) ∧
      -(∑ v, p v * log (collision (K v))) ≤ ∑ v, p v * H (K v) := by
  refine ⟨gibbs_bound hp hp1 (fun v => (collision_pos (hK1 v)).le)
    (fun v _ => collision_pos (hK1 v)) hC htrace, ?_⟩
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (row_bound (hK v) (hK1 v)) (hp v)

/-- The conditional entropy loss is at most the natural logarithm of
the sum of all row collision probabilities, or of any upper bound for it. -/
theorem weighted_row_bound {p : α → ℝ} {K : α → β → ℝ} {C : ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1)
    (hK : ∀ v w, 0 ≤ K v w) (hK1 : ∀ v, ∑ w, K v w = 1)
    (hC : 0 < C) (htrace : ∑ v, collision (K v) ≤ C) :
    H p - log C ≤ ∑ v, p v * H (K v) := by
  have h := weighted_row_pair hp hp1 hK hK1 hC htrace
  exact h.1.trans h.2

end Six.WalkEntropy
