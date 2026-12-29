import Ten.CubeRows
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Stabilizing a reference tuple

Averaging over its pointwise stabilizer preserves both harmonicity
and the alternating identities. The average depends only on which
letters of the reference tuple occur, and at which slots.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic

variable {I X : Type*} (y : I ↪ X)

def pattern (x : I ↪ X) (S : Finset I) : I → I → Prop :=
  fun i j => i ∉ S ∧ x i = y j

def Depends (f : Row I X) := ∀ x z, pattern y x ∅ = pattern y z ∅ → f x = f z

def stab : Subgroup (Perm X) where
  carrier := {p | ∀ i, p (y i) = y i}
  one_mem' _ := rfl
  mul_mem' := fun {a b} ha hb i => (congrArg a (hb i)).trans (ha i)
  inv_mem' := fun {a} ha i => by
    change a.symm (y i) = _
    exact (congrArg a.symm (ha i)).symm.trans (a.symm_apply_apply _)

variable [Fintype I]

theorem orbit (x z : I ↪ X) (e : pattern y x ∅ = pattern y z ∅) :
    ∃ p : stab y, act p.val x = z := by
  have he (i j : I) : x i = y j ↔ z i = y j := by
    simpa [pattern] using Iff.of_eq (congrFun (congrFun e i) j)
  let U := {i // x i ∉ Set.range y}
  let Y := {a // a ∉ Set.range y}
  let f : U → Y := fun i => ⟨x i.val,i.property⟩
  let g : U → Y := fun i => ⟨z i.val,by
    rintro ⟨j,hj⟩
    exact i.property ⟨j,((he _ _).mpr hj.symm).symm⟩⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (x.injective (congrArg (fun a : Y => a.val) h))
  have hg : Function.Injective g :=
    fun _ _ h => Subtype.ext (z.injective (congrArg (fun a : Y => a.val) h))
  obtain ⟨p,hp⟩ := Perm.exists_extending_pair f g hf hg
  let q := Perm.ofSubtype p
  have hq (j : I) : q (y j) = y j :=
    Perm.ofSubtype_apply_of_not_mem p (fun h => h ⟨j,rfl⟩)
  refine ⟨⟨q,hq⟩,Function.Embedding.ext fun i => ?_⟩
  change q (x i) = z i
  by_cases hi : x i ∈ Set.range y
  · obtain ⟨j,hj⟩ := hi
    rw [← hj,hq, (he _ _).mp hj.symm]
  · let a : U := ⟨i,hi⟩
    change Perm.ofSubtype p (f a).val = (g a).val
    rw [Perm.ofSubtype_apply_coe,hp]

variable [Fintype X]

def symm (f : Row I X) : Row I X := fun x => ∑ p : stab y, f (act p.val x)

theorem symm_depends (f : Row I X) : Depends y (symm y f) := by
  intro x z e
  obtain ⟨p,hp⟩ := orbit y x z e
  rw [← hp]
  symm
  exact Fintype.sum_equiv (Equiv.mulRight p) _ _ fun _ => rfl

theorem symm_pure {f : Row I X} (h : Pure f) : Pure (symm y f) := by
  intro i u hu
  unfold symm
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun p _ => h.relabel p.val i u hu

theorem symm_flat {f : Row I X} (h : Flat f) : Flat (symm y f) := by
  intro v hv
  simp only [symm,alt,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun p _ => h.relabel p.val _ hv

omit [Fintype I] in
theorem symm_value (f : Row I X) : symm y f y = Fintype.card (stab y) * f y := by
  have h (p : stab y) : act p.val y = y := Function.Embedding.ext p.property
  simp [symm,h]

end Ten.Harmonic

#print axioms Ten.Harmonic.orbit
#print axioms Ten.Harmonic.symm_pure
