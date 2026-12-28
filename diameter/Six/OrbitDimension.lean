import Mathlib.Analysis.MeanInequalities

/-! Constituent count on 256 commuting factors, paper.tex lines 473–479.
If the dimensions of a tensor summand are dᵢ then its contribution to
the restriction at i equals the product of the other 255 dimensions. -/
noncomputable section
open Finset Real

namespace Six.OrbitDimension

theorem root_product {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∏ i ∈ I, f i) ^ (1/256:ℝ) = ∏ i ∈ I, (f i)^(1/256:ℝ) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi,Real.mul_rpow (hf i) (prod_nonneg fun j _ => hf j),ih]

set_option maxHeartbeats 120000 in
theorem contribution {J : Type*} [Fintype J] (hJ : Fintype.card J = 256) (u : J → ℝ) (hu : ∀ i, 0 < u i) :
    (∏ i, u i)^(255/256:ℝ) ≤ ∑ i, (1/256:ℝ)*((∏ j, u j)/u i) := by
  let P := ∏ i, u i
  have pos : 0 < P := prod_pos fun i _ => hu i
  have eq : (∏ i, P / u i) = P^255 := by
    rw [prod_div_distrib,prod_const,card_univ,hJ]
    change P^256/P = P^255
    rw [show P^256 = P^255 * P from pow_succ P 255, mul_div_cancel_right₀ _ pos.ne']
  have hz (i : J) : 0 ≤ P / u i := div_nonneg pos.le (hu i).le
  have h := Real.geom_mean_le_arith_mean_weighted univ
    (fun _ : J => (1/256:ℝ)) (fun i => P / u i)
    (fun _ _ => by norm_num) (by rw [sum_const,card_univ,hJ,nsmul_eq_mul]; norm_num) (fun i _ => hz i)
  rw [← root_product _ _ hz,eq,← Real.rpow_natCast_mul pos.le] at h
  rw [show ((255:ℕ):ℝ)*(1/256) = 255/256 by norm_num] at h
  exact h

end Six.OrbitDimension
