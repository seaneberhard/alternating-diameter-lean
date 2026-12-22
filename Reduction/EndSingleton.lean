import Reduction.AgreeDouble

/-! In a separated ball the only pairwise agreeing families are empty
or singletons, since the quotient fixes every agreement. -/
open Real Vtlean.NonVN Finset
namespace Babai.Alt.Endgame
open Agreement

theorem separated_cluster {n : ℕ} {S : Finset (A n)} {r : ℝ}
    (hr : 0 ≤ r) (sep : Separated S (36*r)) :
    ClusterBound (ball S r) ((n:ℝ)^(1-(1/100:ℝ))) 1 := by
  intro T sub agree
  refine Nat.cast_le_one.mpr (card_le_one.mpr ?_)
  intro Y hy Z hz
  by_contra ne
  have short : Y⁻¹*Z ∈ ball S (36*r) :=
    ball_mono (by linarith : r+r ≤ 36*r) (mem_ball_mul hr hr (mem_ball_inv (sub hy)) (sub hz))
  have few := sep _ short (fun eq => ne (inv_mul_eq_one.mp eq))
  have many := agree Y hy Z hz
  unfold close at many
  rw [show (1:ℝ)-1/100 = 99/100 by norm_num] at many
  refine few.not_ge (many.trans (Nat.cast_le.mpr (card_le_card ?_)))
  intro x hx
  rw [mem_fixed]
  change Y.val.symm (Z.val x) = x
  rw [← (mem_filter.mp hx).2,Y.val.symm_apply_apply]

end Babai.Alt.Endgame
