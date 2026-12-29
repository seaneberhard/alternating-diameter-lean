import Ten.TypeFactors
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Fintype.Perm

/-!
# Disjoint blocks of slots

An injection of B × U into the slot set gives an action of the product
of B copies of Sym(U). Each factor is the full group on its slice.
-/
open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {B U Ω : Type*} [DecidableEq B]

def parallelRows : (B → Perm U) →* Perm (B × U) where
  toFun f := {
    toFun x := (x.1,f x.1 x.2)
    invFun x := (x.1,(f x.1).symm x.2)
    left_inv := fun x => Prod.ext rfl ((f x.1).symm_apply_apply x.2)
    right_inv := fun x => Prod.ext rfl ((f x.1).apply_symm_apply x.2) }
  map_one' := rfl
  map_mul' _ _ := rfl

variable (e : B × U ↪ Ω)

def embedBlocks : (B → Perm U) →* Perm Ω :=
  (Perm.viaEmbeddingHom e).comp parallelRows

def piece (i : B) : U ↪ Ω :=
  ⟨fun u => e (i,u), fun _ _ h => congrArg Prod.snd (e.injective h)⟩

theorem factor_action (i : B) (g : Perm U) :
    embedBlocks e (slot i g) = g.viaEmbedding (piece e i) := by
  apply Perm.ext
  intro x
  change (parallelRows (slot i g)).viaEmbedding e x = _
  by_cases h : x ∈ Set.range e
  · obtain ⟨⟨j,u⟩,rfl⟩ := h
    rw [Perm.viaEmbedding_apply]
    change e (j,slot i g j u) = _
    by_cases he : j = i
    · subst j
      rw [slot_eq]
      exact (g.viaEmbedding_apply (piece e i) u).symm
    · have ho : e (j,u) ∉ Set.range (piece e i) := by
        rintro ⟨v,hv⟩
        exact he (congrArg Prod.fst (e.injective hv.symm))
      rw [Perm.viaEmbedding_apply_of_notMem _ _ _ ho,slot_ne he]
      rfl
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ h,Perm.viaEmbedding_apply_of_notMem]
    rintro ⟨v,rfl⟩
    exact h ⟨(i,v),rfl⟩

theorem subtype_action (b : U ↪ Ω) (g : Perm U)
    [DecidablePred (fun x => x ∈ Set.range b)] :
    g.viaEmbedding b = Perm.ofSubtype ((Equiv.ofInjective b b.injective).permCongr g) := by
  apply Perm.ext
  intro x
  by_cases h : x ∈ Set.range b
  · obtain ⟨v,rfl⟩ := h
    rw [Perm.viaEmbedding_apply]
    let f := Equiv.ofInjective b b.injective
    change (f (g v)).val = Perm.ofSubtype (f.permCongr g) (f v).val
    rw [Perm.ofSubtype_apply_coe,permCongr_apply,Equiv.symm_apply_apply]
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ h,Perm.ofSubtype_apply_of_not_mem _ h]

variable [Fintype U] [DecidableEq U] [Fintype Ω] [DecidableEq Ω]

theorem test_piece (i : B) (F : Perm Ω → ℝ) (C : ℝ)
    (bound : ∀ (r : Ω → Prop) [DecidablePred r], Fintype.card {x // r x} = Fintype.card U →
      ∑ h : Perm {x // r x}, F (Perm.ofSubtype h) ≤ C * Fintype.card (Perm {x // r x})) :
    ∑ g : Perm U, F (embedBlocks e (slot i g)) ≤ C * Fintype.card (Perm U) := by
  let b := piece e i
  let a := Equiv.ofInjective b b.injective
  have h := bound (fun x => x ∈ Set.range b) (Fintype.card_congr a.symm)
  rw [Fintype.card_congr a.permCongr]
  refine le_trans (le_of_eq ?_) h
  exact Fintype.sum_equiv a.permCongr _ _ fun g =>
    congrArg F ((factor_action e i g).trans (subtype_action b g))

end Ten.Twist

#print axioms Ten.Twist.test_piece
