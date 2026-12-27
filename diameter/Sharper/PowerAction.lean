import PowerBase

/-! Pullback by a random group element. The drop in the Dirichlet form of
a reversible law is the quadratic form of I + T on f - T f. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.PowerAction
open PowerBase BuildWalk

variable {G X : Type*} [Group G] [MulAction G X]

def act (μ : Law G) (f : X → ℝ) (x : X) : ℝ :=
  μ.ex (fun g => f (g • x))

theorem act_conv (μ ν : Law G) (f : X → ℝ) :
    act (conv μ ν) f = act ν (act μ f) := by
  funext x
  simp only [act, conv_ex, mul_smul]
  exact μ.ex_comm ν (fun g h => f (g • h • x))

theorem act_walk (μ : Law G) (j : ℕ) (f : X → ℝ) :
    act (walk μ j) f = (act μ)^[j] f := by
  induction j generalizing f with
  | zero => funext x; simp [walk, act]
  | succ j ih => rw [walk, act_conv, ih, Function.iterate_succ_apply]

theorem act_sub (μ : Law G) (f g : X → ℝ) :
    act μ (f - g) = act μ f - act μ g := by
  funext x
  exact μ.ex_sub (fun h => f (h • x)) (fun h => g (h • x))

theorem act_add (μ : Law G) (f g : X → ℝ) :
    act μ (f + g) = act μ f + act μ g := by
  funext x
  exact μ.ex_add (fun h => f (h • x)) (fun h => g (h • x))

variable [Fintype X]

theorem sum_act (μ : Law G) (f : X → ℝ) : ∑ x, act μ f x = ∑ x, f x :=
  (RandomPrefix.asMean μ).act_sum f

theorem pairing_act (μ : Law G) (f g : X → ℝ) :
    Babai.pairing f (act μ g) = μ.ex (corr f g) :=
  pairing_as_ex (w := RandomPrefix.asMean μ) (W := μ) (fun _ => rfl) f g

theorem self_adjoint {μ : Law G} (hμ : PowerBase.Symm μ) (f g : X → ℝ) :
    Babai.pairing f (act μ g) = Babai.pairing (act μ f) g :=
  BuildWalk.self_adjoint (w := RandomPrefix.asMean μ) (W := μ) (fun _ => rfl) hμ f g

theorem D_eq (μ : Law G) (f : X → ℝ) :
    D μ f = Babai.energy f - Babai.pairing f (act μ f) := by
  rw [pairing_act, D]

theorem energy_act_le (μ : Law G) (f : X → ℝ) :
    Babai.energy (act μ f) ≤ Babai.energy f :=
  (RandomPrefix.asMean μ).act_energy f

theorem pairing_comm (f g : X → ℝ) :
    Babai.pairing f g = Babai.pairing g f :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem pairing_sub_left (f g h : X → ℝ) :
    Babai.pairing (f - g) h = Babai.pairing f h - Babai.pairing g h := by
  simp only [Babai.pairing, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem pairing_sub_right (f g h : X → ℝ) :
    Babai.pairing f (g - h) = Babai.pairing f g - Babai.pairing f h := by
  simp only [Babai.pairing, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem energy_sub (f g : X → ℝ) :
    Babai.energy (f - g) = Babai.energy f - 2 * Babai.pairing f g + Babai.energy g := by
  rw [← Babai.pairing_self, pairing_sub_left, pairing_sub_right, pairing_sub_right,
    Babai.pairing_self, Babai.pairing_self, pairing_comm g f]
  ring

/-- Every averaging operator T satisfies ⟨f,(I + T)f⟩ ≥ 0. -/
theorem plus_nonneg (μ : Law G) (f : X → ℝ) :
    0 ≤ Babai.energy f + Babai.pairing f (act μ f) := by
  have h := Babai.energy_nonneg (fun x => f x + (1 : ℝ) * act μ f x)
  rw [Babai.energy_sum] at h
  linarith only [h, energy_act_le μ f]

theorem D_drop {μ : Law G} (hμ : PowerBase.Symm μ) (f : X → ℝ) :
    D μ f - D μ (act μ f) =
      Babai.energy (f - act μ f) + Babai.pairing (f - act μ f) (act μ (f - act μ f)) := by
  rw [D_eq, D_eq, act_sub, energy_sub, pairing_sub_left, pairing_sub_right,
    pairing_sub_right, self_adjoint hμ f (act μ f), Babai.pairing_self]
  ring

theorem D_act_le {μ : Law G} (hμ : PowerBase.Symm μ) (f : X → ℝ) :
    D μ (act μ f) ≤ D μ f := by
  rw [← sub_nonneg, D_drop hμ]
  exact plus_nonneg μ _

end Diameter250.Faster.Independent.PowerAction
end
