import Ten.CubeFill
import Ten.RowDual

/-!
# Pullback to a subset of the slots and its image

A function on a set S of slots ignoring a slot i pulls back from S
with i erased. Values on tuples that do not extend can be set to zero.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {I X : Type*}

def pullMap (S : Finset I) : Row ↥S X →ₗ[ℝ] Row I X where
  toFun f := pull S f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sectionValue (S : Finset I) (f : Row I X) : Row ↥S X :=
  fun y => if h : ∃ x, sub S x = y then f h.choose else 0

theorem recoverSection (S : Finset I) (f : Row I X)
    (h : ∀ (x z : I ↪ X), sub S x = sub S z → f x = f z) :
    pull S (sectionValue S f) = f := by
  funext x
  have yes : ∃ z, sub S z = sub S x := ⟨x,rfl⟩
  rw [pull,sectionValue,dite_eq_left yes]
  exact h _ _ yes.choose_spec

theorem erase_pull (S : Finset I) (i : ↥S) (u : Row ↥S X) (h : Ignores i u) :
    ∃ v, pull (S.erase i.val) v = pull S u := by
  refine ⟨_,recoverSection _ _ ?_⟩
  intro x z e
  refine h _ _ fun j hj => ?_
  have ne : j.val ≠ i.val := fun h => hj (Subtype.ext h)
  exact congrArg (fun w : ↥(S.erase i.val) ↪ X => w ⟨j,mem_erase.mpr ⟨ne,j.property⟩⟩) e

variable [Fintype I] [Fintype X]

theorem span_rows (φ : Row I X →ₗ[ℝ] ℝ)
    (h : ∀ S : Finset I, ∀ u, Pure u → φ (pull S u) = 0) : φ = 0 := by
  have lower (S : Finset I) : ∀ u, φ (pull S u) = 0 := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      refine vanish (φ.comp (pullMap S)) ?_ (h S)
      intro i u hi
      obtain ⟨v,e⟩ := erase_pull S i u hi
      change φ (pull S u) = 0
      rw [← e]
      exact ih _ (erase_ssubset i.property) v
  apply LinearMap.ext
  intro f
  have eq : pull univ (sectionValue univ f) = f := by
    refine recoverSection _ _ fun x z he => congrArg f (Function.Embedding.ext fun i => ?_)
    exact congrArg (fun w : ↥(univ : Finset I) ↪ X => w ⟨i,mem_univ i⟩) he
  exact eq ▸ lower univ (sectionValue univ f)

end Ten.Harmonic

#print axioms Ten.Harmonic.span_rows
