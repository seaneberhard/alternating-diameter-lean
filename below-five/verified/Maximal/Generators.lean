import Maximal.Section

/-!
# Counting automorphisms by a bounded generating set

A logarithmic set of generators also gives a logarithmic base for
a regular group and a quadratic logarithmic estimate for the index
of its centralizer.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace SparseAction
universe u
variable {G : Type u} [Group G] [Finite G]

variable {H K : Subgroup G} {k b : ℕ}

omit [Finite G] in
theorem rel_card (h : H ≤ K) : H.relIndex K * Nat.card H = Nat.card K := by
  have c := relIndex_mul_card H K
  rw [inf_of_le_left h] at c
  exact c

theorem twice (h : H < K) : 2*Nat.card H ≤ Nat.card K := by
  have ne0 : H.relIndex K ≠ 0 := rel_ne
  have ne1 : H.relIndex K ≠ 1 := fun e => h.not_ge (relIndex_eq_one.mp e)
  exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ H.relIndex K)).trans_eq (rel_card h.le)

theorem extend_gen (k : ℕ) (S : Finset G)
    (enough : Nat.card G < 2^(k+1) * Nat.card (closure (S:Set G))) :
    ∃ T : Finset G, T.card ≤ S.card + k ∧ closure (T:Set G) = ⊤ := by
  induction k generalizing S with
  | zero =>
    refine ⟨S,by omega,?_⟩
    by_contra ne
    rw [zero_add,pow_one] at enough
    exact enough.not_ge ((twice (lt_top_iff_ne_top.mpr ne)).trans_eq card_top)
  | succ k ih =>
    by_cases full : closure (S:Set G) = ⊤
    · exact ⟨S,by omega,full⟩
    have miss : ∃ x, x ∉ closure (S:Set G) := by
      by_contra! h
      exact full (top_unique fun x _ => h x)
    obtain ⟨x,hx⟩ := miss
    let W := insert x S
    have lt : closure (S:Set G) < closure (W:Set G) := by
      refine lt_of_le_of_ne (closure_mono (fun _ h => Finset.mem_insert_of_mem h)) ?_
      intro eq
      rw [eq] at hx
      exact hx (subset_closure (Finset.mem_insert_self _ _))
    have ok : Nat.card G < 2^(k+1) * Nat.card (closure (W:Set G)) := by
      rw [pow_succ _ (k+1),mul_assoc] at enough
      exact enough.trans_le (Nat.mul_le_mul_left _ (twice lt))
    obtain ⟨T,c,t⟩ := ih W ok
    have size : W.card ≤ S.card+1 := Finset.card_insert_le _ _
    exact ⟨T,by omega,t⟩

theorem small_gen (enough : Nat.card G < 2^(k+1)) :
    ∃ T : Finset G, T.card ≤ k ∧ closure (T:Set G) = ⊤ := by
  obtain ⟨T,h,t⟩ := extend_gen (G:=G) k ∅
    (enough.trans_le (Nat.le_mul_of_pos_right _ Nat.card_pos))
  exact ⟨T,by simpa using h,t⟩

theorem aut_count (room : Nat.card G ≤ b) (enough : b < 2^(k+1)) :
    Nat.card (MulAut G) ≤ b^k := by
  obtain ⟨T,c,full⟩ := small_gen (room.trans_lt enough)
  let f : MulAut G → T → G := fun α x => α x.val
  have inj : Function.Injective f := by
    intro α β h
    have eq : α.toMonoidHom = β.toMonoidHom :=
      MonoidHom.eq_of_eqOn_dense full (fun x hx => congrFun h ⟨x,hx⟩)
    exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun eq x)
  apply le_trans (Nat.card_le_card_of_injective f inj)
  rw [Nat.card_fun,show Nat.card T = T.card by simp [Nat.card_eq_fintype_card]]
  exact (Nat.pow_le_pow_left room _).trans
    (Nat.pow_le_pow_right (Nat.card_pos.trans_le room) c)

theorem centralizer_count (H : Subgroup G) (room : Nat.card H ≤ b) (enough : b < 2^(k+1)) :
    (centralizer (H:Set G)).relIndex (normalizer (H:Set G)) ≤ b^k := by
  have key := Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
  rw [normalizerMonoidHom_ker,←index,←relIndex] at key
  exact key.trans (aut_count room enough)

#print axioms small_gen
#print axioms centralizer_count
end SparseAction
end
