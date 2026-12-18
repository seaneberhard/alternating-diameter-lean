import Radius.Induction

/-!
# Including the diameter

A limit from below keeps the coefficient unchanged and requires no
continuity assumption on the volume of balls.
-/

open scoped Pointwise Topology
open Real Vtlean.NonVN Vtlean.FiniteSimple
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] [Finite G] [IsSimpleGroup G] {S : Finset G} {R : ℝ}

theorem simple_growth (hna : ¬ IsMulCommutative G)
    (hS : Subgroup.closure (S : Set G) = ⊤) (hR : 1 ≤ R)
    (hD : R ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ)) :
    1/10^8 * log R ^ 2 ≤ log ((ball S R).card : ℝ) := by
  rcases hR.eq_or_lt with rfl|hr
  · simpa only [Real.log_one, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (show 0 ≤ log ((ball S 1).card : ℝ) from volume_nonneg S 1)
  have cont : ContinuousAt (fun x : ℝ => 1/10^8 * log x ^ 2) R :=
    continuousAt_const.mul ((Real.continuousAt_log (by linarith : R ≠ 0)).pow 2)
  apply le_of_tendsto (cont.continuousWithinAt (s:=Set.Iio R)).tendsto
  filter_upwards [Ico_mem_nhdsLT hr] with t ht
  have proper : ¬ ∀ y, y ∈ ball S t :=
    (diam_le_iff hS (by linarith [ht.1])).not.mp (ht.2.trans_le hD).not_ge
  exact (simple_proper hna hS ht.1 proper).trans (volume_le (ball_mono ht.2.le))

theorem simple_min (hna : ¬ IsMulCommutative G)
    (hS : Subgroup.closure (S : Set G) = ⊤) (hR : 1 ≤ R) :
    min (Nat.card G : ℝ) (exp (1/10^8 * log R ^ 2)) ≤ (ball S R).card := by
  rcases le_total R ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) with h | h
  · apply min_le_of_right_le
    rw [← Real.le_log_iff_exp_le (card_pos S R)]
    exact simple_growth hna hS hR h
  apply min_le_of_left_le
  exact Nat.cast_le.mpr ((card_at_diam hS).symm.le.trans (Finset.card_le_card (ball_mono h)))

theorem diameter (hna : ¬ IsMulCommutative G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    log ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤
      10000 * √(log (Nat.card G : ℝ)) := by
  have hD : 1 ≤ ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) :=
    Nat.one_le_cast.mpr (diam_pos hS)
  have h := simple_growth hna hS hD le_rfl
  rw [card_at_diam hS] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Real.log_nonneg (Nat.one_le_cast.mpr Nat.card_pos))]
  linarith only [h]

end Babai
