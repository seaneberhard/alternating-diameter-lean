import Ten.RowGroup
import Ten.CycleMean

/-!
# Counting the cycles seen on a chosen number of slots

A permutation on u out of N slots has N-u irrelevant fixed points.
If we only know that its support has size at most u, we still know
the exact number of cycles it has on any such u slots.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {Ω U A B : Type*} [Fintype Ω] {p : Perm Ω}

def live (p : Perm Ω) (u : ℕ) := cycles p + u - Fintype.card Ω

theorem enough [DecidableEq Ω] {u : ℕ} (hu : p.support.card ≤ u) :
    Fintype.card Ω ≤ cycles p + u := by
  let f : Function.fixedPoints p → Cycles p := fun x => Quotient.mk _ x.val
  have inj : Function.Injective f := fun x _ e =>
    Subtype.ext (Perm.SameCycle.eq_of_left (Quotient.exact e) x.property)
  have h : Fintype.card (Function.fixedPoints p) ≤ cycles p :=
    Fintype.card_le_of_injective _ inj
  rw [Perm.card_fixedPoints,Perm.sum_cycleType] at h
  omega

omit [Fintype Ω] in
theorem hit [Fintype U] (f : U → Ω) (g : Perm U) (comm : ∀ x, p (f x) = f (g x)) (x : U) :
    p.SameCycle (f (Quotient.mk (Perm.SameCycle.setoid g) x).out) (f x) := by
  have he : g.SameCycle (Quotient.mk (Perm.SameCycle.setoid g) x).out x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid g) x))
  obtain ⟨n,hn⟩ := he.exists_nat_pow_eq
  have he' (y : U) : (p^n) (f y) = f ((g^n) y) := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih,comm]
  exact ⟨(n : ℤ), by rw [zpow_natCast,he',hn]⟩

theorem coverage [Fintype B] (r : Ω → Prop) [DecidablePred r]
    (f : B → Ω) (hits : ∀ x, r x → ∃ b, p.SameCycle (f b) x) :
    live p (Fintype.card {x // r x}) ≤ Fintype.card B := by
  let k : ({x // ¬ r x} ⊕ B) → Cycles p :=
    Sum.elim (fun x => Quotient.mk _ x.val) (fun b => Quotient.mk _ (f b))
  have surj : Function.Surjective k := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      by_cases h : r x
      · obtain ⟨b,hb⟩ := hits x h
        exact ⟨.inr b,Quotient.sound hb⟩
      · exact ⟨.inl ⟨x,h⟩,rfl⟩
  have h := Fintype.card_le_of_surjective _ surj
  rw [Fintype.card_sum,Fintype.card_subtype_compl] at h
  have := Fintype.card_subtype_le r
  unfold live cycles
  omega

theorem supported [DecidableEq Ω] (r : Ω → Prop) [DecidablePred r]
    (fix : ∀ x, ¬r x → p x = x) :
    p.support.card ≤ Fintype.card {x // r x} := by
  rw [← Fintype.card_coe]
  let f : p.support → {x // r x} := fun x =>
    ⟨x.val,by_contra fun hr => Perm.mem_support.mp x.property (fix _ hr)⟩
  exact Fintype.card_le_of_injective f fun _ _ h => Subtype.ext (congrArg (fun x : {x // r x} => x.val) h)

theorem on_subset [DecidableEq Ω] (r : Ω → Prop) [DecidablePred r]
    (g : Perm {x // r x}) :
    (Perm.ofSubtype g).support.card ≤ Fintype.card {x // r x} ∧
      live (Perm.ofSubtype g) (Fintype.card {x // r x}) ≤ cycles g := by
  refine ⟨supported r (fun _ => Perm.ofSubtype_apply_of_not_mem g),?_⟩
  refine coverage r (fun b : Cycles g => b.out.val) fun x hx => ?_
  exact ⟨Quotient.mk _ ⟨x,hx⟩,hit Subtype.val g (Perm.ofSubtype_apply_coe g) ⟨x,hx⟩⟩

namespace Chains
variable (T : Chains p A)

def size := Fintype.card {x // T.active (T.row x)}

theorem row_slots [DecidableEq Ω] (h : T.Rows) :
    (T.hom h).support.card ≤ T.size := supported _ (T.acts_in_rows h).2

theorem row_cycles [Fintype A] (h : T.Rows) :
    live (T.hom h) T.size ≤ ∑ a, cycles (h a) := by
  unfold cycles
  rw [← Fintype.card_sigma]
  refine coverage (fun x => T.active (T.row x))
    (fun b : Σ a, Cycles (h a) => b.2.out.val) fun x hx => ?_
  let a : T.Active := ⟨_,hx⟩
  let y : T.Fibre a := ⟨_,rfl⟩
  exact ⟨⟨a, Quotient.mk _ y⟩,hit Subtype.val (h a) (T.inside h a) y⟩

end Chains
end Ten.Twist

#print axioms Ten.Twist.Chains.row_cycles
#print axioms Ten.Twist.on_subset
