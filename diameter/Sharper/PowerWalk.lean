import PowerAction

/-! Linear cost of a power of any reversible walk. Moving one step to
each side of the pairing works even when the spectrum meets [-1, 0). -/
noncomputable section

namespace Diameter250.Faster.Independent.PowerWalk
open PowerBase PowerAction

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

theorem energy_drop_le (μ : Law G) (f : X → ℝ) :
    Babai.energy f - Babai.energy (act μ f) ≤ 2 * D μ f := by
  have h := Babai.energy_nonneg (f - act μ f)
  rw [energy_sub] at h
  rw [D_eq]
  linarith only [h]

theorem D_walk_add_two (μ : Law G) (hμ : PowerBase.Symm μ) (j : ℕ) (f : X → ℝ) :
    D (walk μ (j + 2)) f = Babai.energy f - Babai.energy (act μ f) +
      D (walk μ j) (act μ f) := by
  rw [D_eq, D_eq, act_walk, act_walk, Function.iterate_succ_apply' _ (j + 1),
    Function.iterate_succ_apply _ j, self_adjoint hμ]
  ring

/-- A reversible walk of length j costs at most j one-step Dirichlet forms. -/
theorem D_walk_le (μ : Law G) (hμ : PowerBase.Symm μ) (j : ℕ) (f : X → ℝ) :
    D (walk μ j) f ≤ (j : ℝ) * D μ f := by
  revert f
  induction j using Nat.twoStepInduction with
  | zero =>
    intro f
    simp only [D_eq, act_walk, Function.iterate_zero_apply, Babai.pairing_self,
      sub_self, Nat.cast_zero, zero_mul, le_refl]
  | one =>
    intro f
    simp only [D_eq, act_walk, Function.iterate_one, Nat.cast_one, one_mul, le_refl]
  | more j ih _ =>
    intro f
    rw [D_walk_add_two μ hμ, Nat.cast_add, Nat.cast_ofNat]
    have h := (ih (act μ f)).trans
      (mul_le_mul_of_nonneg_left (D_act_le hμ f) (Nat.cast_nonneg j : (0 : ℝ) ≤ j))
    linarith only [energy_drop_le μ f, h]

end Diameter250.Faster.Independent.PowerWalk
