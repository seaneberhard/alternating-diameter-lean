import Reduction.AgreeDouble

/-! A single progress measure. If the logarithmic volume cannot pay for
doubling, the volume itself grows by a fixed factor at the next radius. -/
noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Endgame

def ratio (D : ℝ) := 1 + 1/(6*D+1)

theorem ratio_bounds {D : ℝ} (hd : 0 < D) :
    1 < ratio D ∧ ratio D ≤ 2 := by
  have hp : 0 < 6*D+1 := by positivity
  have upper : 1/(6*D+1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  unfold ratio
  exact ⟨lt_add_of_pos_right _ (by positivity),by linarith⟩

theorem product_step {n k : ℕ} {S : Finset (A n)} {r C D : ℝ}
    (hd : 0 < D) (hc : 1 ≤ C) (hr : 0 ≤ r) (lev : Level S r k)
    (gain : Agreement.expense S r k ≤ 6*(volume S (36*r)-volume S r))
    (dbl : D * Agreement.expense S r k ≤ volume S r → Level S (C*r) (2*k)) :
    ∃ j, (j=k ∨ j=2*k) ∧ Level S (max 36 C*r) j ∧
      ratio D*((k:ℝ)*volume S r) ≤ j*volume S (max 36 C*r) := by
  have up : r ≤ max 36 C*r := le_mul_of_one_le_left hr (hc.trans (le_max_right _ _))
  by_cases pay : D * Agreement.expense S r k ≤ volume S r
  · refine ⟨2*k,Or.inr rfl,(dbl pay).radius
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr),?_⟩
    rw [← mul_assoc,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (ratio_bounds hd).2 (Nat.cast_nonneg k))
      (volume_le (ball_mono up)) (volume_nonneg _ _) (by positivity)
  refine ⟨k,Or.inl rfl,lev.radius up,?_⟩
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  refine le_trans ?_ (volume_le (ball_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)))
  have grow : 0 ≤ volume S (36*r)-volume S r :=
    sub_nonneg.mpr (volume_le (ball_mono (by linarith)))
  rw [ratio,add_mul,one_mul,div_mul_eq_mul_div,one_mul,← le_sub_iff_add_le']
  apply (div_le_iff₀ (by positivity : 0 < 6*D+1)).mpr
  linarith only [grow,lt_of_not_ge pay,mul_le_mul_of_nonneg_left gain hd.le]

end Babai.Alt.Endgame
end
