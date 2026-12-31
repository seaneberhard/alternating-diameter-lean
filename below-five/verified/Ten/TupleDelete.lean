import Ten.LiveCycles
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Deleting the cycles of a twist of an injective tuple

An equivariant injection is determined by its values on any chosen
set of fixed slots and one arbitrary label on each remaining cycle.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {Ω X : Type*} (p : Perm Ω) (g : Perm X)

def Good (x : Ω ↪ X) := ∀ i, x (p i) = g (x i)

def fixed [Fintype X] (g : Perm X) := Fintype.card (Function.fixedPoints g)

theorem agree [Fintype Ω] {x y : Ω ↪ X} (hx : Good p g x) (hy : Good p g y)
    {i j : Ω} (same : p.SameCycle i j) (h : x i = y i) : x j = y j := by
  obtain ⟨k,rfl⟩ := same.exists_nat_pow_eq
  clear same
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply,hx,hy,ih]

variable [Fintype Ω] [DecidableEq Ω] [Fintype X]

omit [DecidableEq Ω] in
theorem delete (S : Finset Ω) (hf : ∀ i ∈ S, p i = i) :
    Fintype.card {x // Good p g x} ≤
      (fixed g).descFactorial S.card * Fintype.card X ^ (cycles p - S.card) := by
  let q : Ω → Cycles p := Quotient.mk _
  let R := (S.image q)ᶜ
  have hs : (S.image q).card = S.card := by
    refine card_image_iff.mpr fun i hi j _ e => ?_
    exact Perm.SameCycle.eq_of_left (Quotient.exact e) (hf i hi)
  have hr : R.card = cycles p - S.card := by rw [← hs,card_compl]; rfl
  let read : {x // Good p g x} → (S ↪ Function.fixedPoints g) := fun x =>
    ⟨fun i => ⟨x.val i.val,by
      change g (x.val i.val) = x.val i.val
      rw [← x.property,hf i.val i.property]⟩,
     fun i j e => Subtype.ext (x.val.injective
        (congrArg (fun a : Function.fixedPoints g => a.val) e))⟩
  let f : {x // Good p g x} → (S ↪ Function.fixedPoints g) × (R → X) :=
    fun x => (read x,fun r => x.val r.val.out)
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    by_cases h : q i ∈ S.image q
    · obtain ⟨j,hj,he⟩ := mem_image.mp h
      apply agree p g x.property y.property (Quotient.exact he)
      exact congrArg (fun a => (a.1 ⟨j,hj⟩).val) e
    · let a : R := ⟨q i,mem_compl.mpr h⟩
      apply agree p g x.property y.property
        (Quotient.exact (Quotient.out_eq (q i)) : p.SameCycle (q i).out i)
      exact congrArg (fun t => t.2 a) e
  have h := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_coe,hr] at h

theorem drop_slots {u : ℕ} (hp : p.support.card ≤ u) (hu : u ≤ Fintype.card Ω) :
    Fintype.card {x // Good p g x} ≤
      (fixed g).descFactorial (Fintype.card Ω - u) * Fintype.card X ^ live p u := by
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (s:=p.supportᶜ)
    (show Fintype.card Ω - u ≤ p.supportᶜ.card by rw [card_compl];omega)
  have hf (i : Ω) (hi : i ∈ S) : p i = i := by
    by_contra h
    exact (mem_compl.mp (hs hi)) (Perm.mem_support.mpr h)
  have e := delete p g S hf
  rw [hc,show cycles p - (Fintype.card Ω - u) = live p u by unfold live; omega] at e
  exact e

end Ten.Twist

#print axioms Ten.Twist.drop_slots
