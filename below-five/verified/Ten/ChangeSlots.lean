import Ten.RowMoves
import Mathlib.LinearAlgebra.Trace

/-!
# Changing slot names does not change the harmonic trace

Using a bijection of the domains gives an explicit linear equivalence
intertwining the two restrictions and all their powers.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {I J X K : Type*}

def rename (e : I ≃ J) (X : Type*) : (J ↪ X) ≃ (I ↪ X) where
  toFun x := e.toEmbedding.trans x
  invFun x := e.symm.toEmbedding.trans x
  left_inv x := Function.Embedding.ext fun j => congrArg x (e.apply_symm_apply j)
  right_inv x := Function.Embedding.ext fun i => congrArg x (e.symm_apply_apply i)

variable [Fintype I] [Fintype J] [Fintype X] (e : I ≃ J)

theorem change_slots {f : Row I X} (h : Pure f) :
    Pure (fun x => f (rename e X x)) := by
  intro j u hu
  have low : Ignores (e.symm j) (fun x => u ((rename e X).symm x)) :=
    fun a b eq => hu _ _ fun i hi =>
      eq (e.symm i) (fun e' => hi (e.symm.injective e'))
  refine Eq.trans ?_ (h _ _ low)
  refine Fintype.sum_equiv (rename e X) _ _ fun x => ?_
  rw [Equiv.symm_apply_apply]

def transport (X : Type*) [Fintype X] : space I X ≃ₗ[ℝ] space J X where
  toFun f := ⟨fun x => f.val (rename e X x),change_slots e f.property⟩
  invFun f := ⟨fun x => f.val (rename e.symm X x),change_slots e.symm f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun x => congrArg f.val ((rename e X).apply_symm_apply x))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val ((rename e X).symm_apply_apply x))

variable [Fintype K] (w : K → ℝ) (g : K → Perm X)

theorem change_piece (f : space I X) :
    transport e X (piece w g I f) = piece w g J (transport e X f) := rfl

def mass (I : Type*) [Fintype I] (m : ℕ) : ℝ :=
  LinearMap.trace ℝ (space I X) ((piece w g I)^m)

include e in
theorem change_mass (m : ℕ) : mass w g I m = mass w g J m := by
  have h : (transport e X).conjAlgEquiv ℝ (piece w g I) = piece w g J := by
    apply LinearMap.ext
    intro v
    change transport e X (piece w g I ((transport e X).symm v)) = _
    rw [change_piece,LinearEquiv.apply_symm_apply]
  unfold mass
  rw [← h, ← map_pow,LinearMap.trace_map]

end Ten.Harmonic

#print axioms Ten.Harmonic.change_mass
