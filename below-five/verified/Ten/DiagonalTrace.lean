import Ten.ClassAction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace

/-!
# Trace by orthogonal pieces

We retain only finitely many nonzero joint eigenspaces. The trace of
an operator preserving them is the sum of the traces of its restrictions.
-/

open Finset
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Twist

variable {I : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : I → Submodule ℝ E)

theorem finite_span (top : (⨆ i, W i) = ⊤) :
    ∃ s : Finset I, (∀ i ∈ s, W i ≠ ⊥) ∧ (⨆ i : s, W i.val) = ⊤ := by
  have h : IsCompactElement (⊤ : Submodule ℝ E) :=
    (Submodule.fg_iff_compact _).mp (Module.finite_def.mp inferInstance)
  obtain ⟨t,ht⟩ := h.exists_finset_of_le_iSup W top.ge
  let s := t.filter (fun i => W i ≠ ⊥)
  refine ⟨s,fun _ hi => (mem_filter.mp hi).2,top_unique (ht.trans ?_)⟩
  refine iSup_le fun i => iSup_le fun hi => ?_
  by_cases he : W i = ⊥
  · rw [he]; exact bot_le
  · exact le_iSup (fun j : s => W j.val) ⟨i,mem_filter.mpr ⟨hi,he⟩⟩

variable [Fintype I] (top : (⨆ i, W i) = ⊤)
    (orth : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, ⟪x,y⟫ = 0)

def proj (i : I) : E →ₗ[ℝ] W i := (W i).orthogonalProjectionOnto.toLinearMap

include top orth

theorem decompose :
    ∑ i, ((W i).subtype.comp (proj W i)) = (1 : Module.End ℝ E) := by
  let P := ∑ i, ((W i).subtype.comp (proj W i))
  have h : (⨆ i, W i) ≤ LinearMap.ker (P-1) := by
    refine iSup_le fun i x hx => ?_
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    unfold P
    rw [LinearMap.sum_apply, sum_eq_single i]
    · exact congrArg (W i).subtype
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨x,hx⟩ : W i))
    · intro j _ hji
      have hp : proj W j x = 0 :=
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (fun y hy => orth j i hji y hy x hx)
      rw [LinearMap.comp_apply,hp,map_zero]
    · simp
  rw [top,top_le_iff,LinearMap.ker_eq_top,sub_eq_zero] at h
  exact h

theorem split_trace (L : Module.End ℝ E) (L' : ∀ i, Module.End ℝ (W i))
    (intertwine : ∀ i (x : W i), L x = L' i x) :
    LinearMap.trace ℝ E L = ∑ i, LinearMap.trace ℝ (W i) (L' i) := by
  calc
    _ = LinearMap.trace ℝ E
        (∑ i, ((W i).subtype.comp (proj W i)).comp L) := by
      congr 1
      apply LinearMap.ext
      intro x
      have e := LinearMap.congr_fun (decompose W top orth) (L x)
      rw [LinearMap.sum_apply] at e
      rw [LinearMap.sum_apply]
      exact e.symm
    _ = _ := by
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [LinearMap.comp_assoc,LinearMap.trace_comp_comm']
      congr 1
      apply LinearMap.ext
      intro x
      change proj W i (L x) = L' i x
      rw [intertwine]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

end Ten.Twist

#print axioms Ten.Twist.split_trace
