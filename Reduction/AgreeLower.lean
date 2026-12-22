import Reduction.AgreeBase

/-! A correct row earns one point. Any row admitting a wrong answer
loses one point, whether or not it also earned one. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails Rates
variable {n : ℕ} {J B : Finset (A n)} {μ : Law B}
    {D : Fin n → Finset (Fin n)} {s w : ℝ}

theorem score_lower (hn : 4 ≤ n) (hj : J.Nonempty) (mix : Spread μ id 2 (1/2))
    (size : ∀ i, ((D i).card:ℝ) ≤ w) (hs : 0 ≤ s)
    (high : (n:ℝ)*J.card*s ≤ Tails.hits J D) (d : ℕ) :
    (n:ℝ)*((s/2)^d - (n:ℝ)*(8*w/n)^d) ≤
      (experiment μ hj d).mean (fun t => score D t.1 t.2) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp : (0:ℝ) < J.card := Nat.cast_pos.mpr (card_pos.mpr hj)
  have earn (x : Fin n) : (s/2)^d ≤
      (experiment μ hj d).prob (fun t => passes D x x t.1 t.2) := by
    rw [Tails.repeated]
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ (test_lower hj mix D x)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right high (show 0 ≤ 1/2*(n:ℝ)⁻¹ by positivity)) (inv_nonneg.mpr hp.le))
    exact le_of_eq (by field_simp)
  let ν := experiment μ hj d
  unfold score rightCount wrongCount
  rw [ν.mean_sub (fun t => ∑ x, bit (passes D x x t.1 t.2))
      (fun t => ∑ x, bit (∃ z, x ≠ z ∧ passes D x z t.1 t.2)),
    ν.linear_sum univ (fun x t => bit (passes D x x t.1 t.2)),
    ν.linear_sum univ (fun x t => bit (∃ z, x ≠ z ∧ passes D x z t.1 t.2)),
    ← sum_sub_distrib]
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using!
    sum_le_sum (s:=univ) (fun x _ => sub_le_sub (earn x) (errors hn hj mix size d x))

end Babai.Alt.Agreement
end
