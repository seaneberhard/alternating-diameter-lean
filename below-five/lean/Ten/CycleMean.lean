import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Moments of the number of cycles, including fixed points

With z available colours there are at least z ^ cycles p colourings
fixed by p. The orbits are classified by the colour counts. Burnside
therefore suffices for the needed estimate, even for z growing with n.
-/

open Finset Equiv MulAction
open scoped Classical
noncomputable section
namespace Ten.Twist
variable {U : Type*} [Fintype U]

abbrev Cycles (p : Perm U) := Quotient (Perm.SameCycle.setoid p)

def cycles (p : Perm U) := Fintype.card (Cycles p)

abbrev Paint (U : Type*) (z : ℕ) := U → Fin z
abbrev Scenes (U : Type*) (z : ℕ) := Quotient (orbitRel (Perm U)ᵈᵐᵃ (Paint U z))

theorem paint_bound [DecidableEq U] (z : ℕ) (p : Perm U) :
    z ^ cycles p ≤ Fintype.card (fixedBy (Paint U z) (DomMulAct.mk p)) := by
  let f : (Cycles p → Fin z) → fixedBy (Paint U z) (DomMulAct.mk p) := fun a =>
    ⟨fun x => a (Quotient.mk _ x),by
      apply funext
      intro x
      change a (Quotient.mk _ (p x)) = a (Quotient.mk _ x)
      exact congrArg a (Quotient.sound (Perm.SameCycle.refl p x).apply_left)⟩
  have inj : Function.Injective f := by
    intro a b h
    funext x
    induction x using Quotient.inductionOn with
    | _ y => exact congrFun (congrArg Subtype.val h) y
  simpa [Fintype.card_fun, cycles] using Fintype.card_le_of_injective _ inj

theorem histogram (U : Type*) [Fintype U] [DecidableEq U] (z : ℕ) :
    Fintype.card (Scenes U z) ≤ (Fintype.card U + 1) ^ z := by
  let hist : Scenes U z → Fin z → Fin (Fintype.card U + 1) := fun q c =>
    ⟨Fintype.card {x // q.out x = c}, Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩
  have inj : Function.Injective hist := by
    intro a b h
    let e : ∀ c, {x // a.out x = c} ≃ {x // b.out x = c} :=
      fun c => Fintype.equivOfCardEq (congrArg Fin.val (congrFun h c))
    have eq : (Quotient.mk _ a.out : Scenes U z) = Quotient.mk _ b.out := by
      apply Quotient.sound
      refine orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨DomMulAct.mk (ofFiberEquiv e),?_⟩)
      exact funext (ofFiberEquiv_map e)
    rwa [Quotient.out_eq, Quotient.out_eq] at eq
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ inj

theorem cycle_mean (U : Type*) [Fintype U] [DecidableEq U] (z : ℕ) :
    ∑ p : Perm U, z ^ cycles p ≤ (Fintype.card U + 1) ^ z * Fintype.card (Perm U) := by
  let e : Perm U ≃ (Perm U)ᵈᵐᵃ := DomMulAct.mk
  let _ : Fintype (Perm U)ᵈᵐᵃ := Fintype.ofEquiv _ e
  calc
    _ ≤ ∑ p : Perm U, Fintype.card (fixedBy (Paint U z) (e p)) :=
      sum_le_sum fun p _ => paint_bound z p
    _ = ∑ g : (Perm U)ᵈᵐᵃ, Fintype.card (fixedBy (Paint U z) g) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = Fintype.card (Scenes U z) * Fintype.card (Perm U) := by
      rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, Fintype.card_congr e]
    _ ≤ _ := Nat.mul_le_mul_right _ (histogram U z)
end Ten.Twist

#print axioms Ten.Twist.cycle_mean
