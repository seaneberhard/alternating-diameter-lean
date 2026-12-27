import GridPrice

/-! The variance bound for repeated grids with arbitrary fixed arity. -/

noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinPrice

private lemma decays (C : ℝ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, C / (n : ℝ)^x ≤ δ := by
  filter_upwards [eventually_room, absorb (C/δ) hx] with n hn h
  rw [div_le_iff₀ (rpow_pos_of_pos hn.pos _), mul_comm]
  exact (div_le_iff₀ hδ).mp h

/-- The diagonal contribution decays when the total exponent from the grid
and the bound on the squared entries exceeds one. -/
theorem price (q : ℕ) {A d a t : ℝ} (ha : 0 < a) (hq : 1 < a*(q:ℝ)+d)
    (hA : 1 ≤ A) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : ℕ), (n:ℝ)^a ≤ (l:ℝ) →
      (q:ℝ)*(4*A)^2/(l:ℝ) + 16*(A*(n:ℝ)^(-d))*A*(n:ℝ)/(l:ℝ)^q ≤ t^2/16 := by
  have hδ : 0 < t^2/32 := by positivity
  filter_upwards [eventually_room, decays ((q:ℝ) * (4*A)^2) hδ ha,
    decays (16*A^2) hδ (sub_pos.mpr hq)] with n hn h₁ h₂
  intro l width
  have hp := hn.pos
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have first : (q:ℝ) * (4*A)^2 / l ≤ t^2/32 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) width).trans h₁
  have second : 16*(A*(n:ℝ)^(-d))*A*n / (l:ℝ)^q ≤ t^2/32 := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (rpow_pos_of_pos hp a).le width q)).trans
    calc
      _ = 16*A^2 * ((n:ℝ)^(-d) * n / ((n:ℝ)^a)^q) := by ring
      _ = 16*A^2 / (n:ℝ)^(a * (q:ℝ) + d - 1) := by
        rw [← rpow_add_one hp.ne', ← rpow_mul_natCast hp.le, ← rpow_sub hp,
          div_eq_mul_inv, ← rpow_neg hp.le]
        ring_nf
      _ ≤ _ := h₂
  linarith only [first, second]

end Diameter250.Faster.Independent.ThinPrice
end
