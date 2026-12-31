import Maximal.Peak

/-!
# The last noncentral commutators

Quotienting by a central subgroup inside the third lower central
term preserves maximality. In a minimal counterexample the third
term is therefore central with no proper nontrivial subgroup.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace SparseAction
universe u
variable {G : Type u} [Group G] [Finite G]

def third (G : Type*) [Group G] := ⁅(⊤ : Subgroup G),_root_.commutator G⁆

structure Thin (H : Subgroup G) : Prop where
  ne : H ≠ ⊥
  central : H ≤ center G
  onto : ∀ T : Subgroup G, T ≤ H → T ≠ ⊥ → H ≤ T

theorem card_two {H : Subgroup G} (ne : H ≠ ⊥) : 1 < Nat.card H := by
  have p : 0 < Nat.card H := Nat.card_pos
  have q : Nat.card H ≠ 1 := mt card_eq_one.mp ne
  omega

theorem quot_smaller {N : Subgroup G} [N.Normal] (pos : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  have hp : 0 < N.index := Nat.card_pos
  have a := mul_lt_mul_of_pos_left (card_two pos) hp
  rw [mul_one,index_mul_card] at a
  exact a

theorem induction_peak
    (step : ∀ {Q : Type u} [Group Q] [Finite Q], Peak Q → Thin (third Q) → False)
    (h : Peak G) : third G = ⊥ := by
  suffices aux : ∀ m : ℕ, ∀ {Q : Type u} [Group Q] [Finite Q], Nat.card Q ≤ m →
      Peak Q → third Q = ⊥ by
    exact aux (Nat.card G) le_rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q _ _ size best
    by_contra ne
    have : Group.IsNilpotent Q := best.nilpotent
    have : (third Q).Normal := by unfold third; infer_instance
    have le : third Q ≤ _root_.commutator Q := commutator_le_right _ _
    have force (N : Subgroup Q) (nz : N ≠ ⊥) (below : N ≤ third Q)
        (cent : N ≤ center Q) : third Q ≤ N := by
      have : N.Normal := normal_of_le_center cent
      let f := QuotientGroup.mk' N
      have e : f.ker = N := QuotientGroup.ker_mk' N
      have s : Function.Surjective f := QuotientGroup.mk'_surjective N
      have b := best.descend f s (e.le.trans (below.trans le))
      have z := ih _ ((quot_smaller nz).trans_le size) le_rfl b
      rw [←e,←Subgroup.map_eq_bot_iff,third,map_commutator,map_top_of_surjective _ s,
        map_commutator_of_surjective s]
      exact z
    have c : third Q ≤ center Q :=
      (force _ (Group.IsNilpotent.inf_center_ne_bot_of_normal ne) inf_le_left inf_le_right).trans
        inf_le_right
    exact step best ⟨ne,c,fun T inside nz => force T nz inside (inside.trans c)⟩

#print axioms induction_peak
end SparseAction
end
