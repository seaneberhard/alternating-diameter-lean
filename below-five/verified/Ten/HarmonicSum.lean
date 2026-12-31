import Ten.IndependentRows
import Ten.PullRows

/-!
# Harmonic decomposition of injective tuples

The summands are indexed by subsets of slots. The sum is direct for
twice as many letters as slots, but the summands need not be orthogonal.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {I X : Type*} [Fintype I] [Fintype X]

abbrev Parts (I X : Type*) [Fintype X] := ∀ S : Finset I, space ↥S X

def glue : Parts I X →ₗ[ℝ] Row I X where
  toFun f x := ∑ S, pull S (f S).val x
  map_add' f g := by
    funext x
    change ∑ S, (pull S (f S).val x + pull S (g S).val x) = _
    rw [sum_add_distrib]; rfl
  map_smul' a f := by
    funext x
    change ∑ S, a * pull S (f S).val x = a * ∑ S, pull S (f S).val x
    rw [mul_sum]

theorem glue_single (S : Finset I) (u : space ↥S X) :
    glue (I:=I) (X:=X) (Pi.single S u) = pull S u.val := by
  funext x
  change ∑ T : Finset I, pull T ((Pi.single S u : Parts I X) T).val x = _
  rw [sum_eq_single S]
  · rw [Pi.single_eq_same]
  · intro T _ h
    rw [Pi.single_eq_of_ne h]
    rfl
  · simp

theorem onto : Function.Surjective (glue (I:=I) (X:=X)) := by
  rw [← LinearMap.range_eq_top,← Submodule.dualAnnihilator_eq_bot_iff,eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  refine span_rows _ fun S u hu => ?_
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ ⟨_,glue_single S ⟨u,hu⟩⟩

theorem inj (large : 2 * Fintype.card I ≤ Fintype.card X) :
    Function.Injective (glue (I:=I) (X:=X)) := by
  intro f g eq
  have hz : glue (f-g) = 0 := by rw [map_sub,eq,sub_self]
  have z := independent_rows (fun S => ((f-g) S).val) large
    (fun S => ((f-g) S).property) (fun x => congrFun hz x)
  apply sub_eq_zero.mp
  exact funext fun S => Subtype.ext (z S)

def decomp (large : 2 * Fintype.card I ≤ Fintype.card X) :
    Parts I X ≃ₗ[ℝ] Row I X :=
  LinearEquiv.ofBijective glue ⟨inj large,onto⟩

end Ten.Harmonic

#print axioms Ten.Harmonic.decomp
