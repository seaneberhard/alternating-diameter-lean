import Coordinates

/-!
In the opening gap argument take the map dropping one tuple coordinate.
The norm of its fibre has unit counting energy. A face with mass above
twice the average has norm separated from the uniform mean. Its discarded
mass is therefore bounded by the centred energy to which the preceding
degree gap applies. For threshold 4 / n^p use TensorRatio.tuple_ratio.
-/
noncomputable section
open Finset Real Babai.Alt
namespace Diameter250.Faster.Independent.SameHeavy
open Core Coord

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem energy_fibres (L : X → Y) (f : X → ℝ) :
    Babai.energy (fun y => √(FixedMass.marginal L f y)) = Babai.energy f := by
  have hn (y : Y) : 0 ≤ FixedMass.marginal L f y := by
    apply sum_nonneg
    intro x _
    split
    · exact sq_nonneg _
    · exact le_rfl
  simp only [Babai.energy, Real.sq_sqrt (hn _)]
  unfold FixedMass.marginal
  rw [sum_comm]
  simp

theorem loss_le_variance (L : X → Y) (f : X → ℝ) (hf : Babai.energy f = 1)
    {τ : ℝ} (hτ : 2 / (Fintype.card Y : ℝ) ≤ τ) :
    FixedMass.loss L f τ ≤ 12 * Babai.energy
      (fun y => √(FixedMass.marginal L f y) - Babai.unif (fun z => √(FixedMass.marginal L f z))) := by
  let g (y : Y) := √(FixedMass.marginal L f y)
  let H := FixedMass.heavy L f τ
  have hg : Babai.energy g = 1 := (energy_fibres L f).trans hf
  have hl : FixedMass.loss L f τ = ∑ y ∈ H, FixedMass.marginal L f y := by
    unfold FixedMass.marginal
    rw [sum_comm, FixedMass.loss_eq]
    apply sum_congr rfl
    intro x _
    by_cases hx : L x ∈ FixedMass.heavy L f τ <;> simp [H, hx]
  change FixedMass.loss L f τ ≤ 12 * Babai.energy (fun y => g y - Babai.unif g)
  rw [hl, Babai.energy, mul_sum]
  unfold H FixedMass.heavy
  rw [sum_filter]
  apply sum_le_sum
  intro y _
  split
  · rename_i hy
    have : Nonempty Y := ⟨y⟩
    have hp : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hu : (Babai.unif g)^2 ≤ (Fintype.card Y : ℝ)⁻¹ := by
      have hs := Babai.sum_sq_le g
      rw [hg, mul_one] at hs
      rw [Babai.unif, mul_pow]
      refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
      rw [sq, mul_assoc, inv_mul_cancel₀ hp, mul_one]
    have he : g y ^ 2 = FixedMass.marginal L f y := by
      apply Real.sq_sqrt
      exact (le_trans (by positivity) hτ).trans hy.le
    rw [← he]
    rw [div_eq_mul_inv] at hτ
    linarith only [hu, hτ, hy, he, sq_nonneg (2 * g y - 3 * Babai.unif g)]
  · positivity

theorem face_loss {n p : ℕ} {τ : ℝ} (f : Tuples n (p+1) → ℝ)
    (hf : Babai.energy f = 1) (hτ : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ τ)
    (c : Option (Fin p)) :
    FixedMass.loss (Coord.face c) f τ ≤ 16 * Babai.energy
      (fun y => √(FixedMass.marginal (Coord.face c) f y) -
        Babai.unif (fun z => √(FixedMass.marginal (Coord.face c) f z))) := by
  exact (loss_le_variance (Coord.face c) f hf hτ).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Babai.energy_nonneg _))

end Diameter250.Faster.Independent.SameHeavy
end
