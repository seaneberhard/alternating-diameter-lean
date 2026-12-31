import Amplify.Bounds

/-!
# A size bound using the extra noncommutation input
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}
variable [Fintype Ω] [Finite G]

omit [Finite G] in
theorem faithful_three (s : Sparse G Ω F) (h : Room (Fintype.card Ω) F) :
    kernel (⊤ : Subgroup G) (Set.univ:Set Ω) = ⊥ := by
  apply (eq_bot_iff_forall _).mpr
  intro g hg
  by_contra ne
  have f : fixed Ω g = univ := eq_univ_iff_forall.mpr
    (fun x => mem_fixed.mpr (hg.2 _ (Set.mem_univ _)))
  have z := s g ne
  rw [f,card_univ] at z
  exact h.positive.not_ge z

theorem simplify_three (N k : ℕ) :
    (N*N)^(6*k)*threshold (N^4) (8*k) = N^(140*k+8) := by
  unfold threshold limit
  rw [←pow_two,←pow_two,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
  congr 1
  ring

theorem cross_order (s : Sparse G Ω F) (room : Room (Fintype.card Ω) F)
    (cross : CrossBound G (Fintype.card Ω))
    (bits : Fintype.card Ω < 2^k) :
    Nat.card G ≤ Fintype.card Ω ^ (140*k+8) := by
  let N := Fintype.card Ω
  have p : 0 < N := (Nat.zero_le _).trans_lt room.positive
  have e : Nat.card Ω = N := Nat.card_eq_fintype_card
  have first : N^4*N^4 < 2^(8*k+1) := by
    have z := Nat.pow_lt_pow_left bits (show 8 ≠ 0 by decide)
    rw [←pow_mul,mul_comm k 8] at z
    rw [←pow_add]
    exact z.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have second : N^4*Nat.card Ω^2 < 2^(6*k) := by
    rw [e,←pow_add,mul_comm 6 k,pow_mul]
    exact Nat.pow_lt_pow_left bits (by decide)
  have small : Nat.card (kernel (⊤ : Subgroup G) (Set.univ:Set Ω)) ≤ N^4 := by
    rw [faithful_three s room,card_bot]
    exact Nat.pow_pos p
  have a := estimate (p.trans_eq e.symm) (with_cross s room cross) first second small
  rw [e] at a
  exact a.trans_eq (simplify_three N k)


#print axioms cross_order
end SparseAction
end
