import SmallAction.Size

/-!
# An elementary order bound below square-root fixity

Write N for the degree. If every nonidentity element fixes at most
F letters, with F(F+1) < N, then the group has order at most
N^(82s+6) for every natural number s with N < 2^s.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {X Y W : Set Ω} {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

variable [Finite G] [Fintype Ω]

omit [Finite G] in
theorem faithful (s : Sparse G Ω F) (h : F*(F+1) < Fintype.card Ω) :
    kernel (⊤ : Subgroup G) (Set.univ:Set Ω) = ⊥ := by
  apply (eq_bot_iff_forall _).mpr
  intro g hg
  by_contra ne
  have f : fixed Ω g = univ := eq_univ_iff_forall.mpr
    (fun x => mem_fixed.mpr (hg.2 _ (Set.mem_univ _)))
  have z := s g ne
  rw [f,card_univ] at z
  exact h.not_ge (z.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem simplify_bound (N k : ℕ) :
    (N*N)^(5*k)*threshold (N^3) (6*k) = N^(82*k+6) := by
  unfold threshold limit
  rw [←pow_two,←pow_two,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
  congr 1
  ring

theorem fixity (s : Sparse G Ω F) (room : F*(F+1) < Fintype.card Ω)
    (bits : Fintype.card Ω < 2^k) :
    Nat.card G ≤ Fintype.card Ω ^ (82*k+6) := by
  let N := Fintype.card Ω
  have p : 0 < N := (Nat.zero_le _).trans_lt room
  have e : Nat.card Ω = N := Nat.card_eq_fintype_card
  have first : N^3*N^3 < 2^(6*k+1) := by
    have z := Nat.pow_lt_pow_left bits (show 6 ≠ 0 by decide)
    rw [←pow_mul,mul_comm k 6] at z
    rw [←pow_add]
    exact z.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have second : N^3*Nat.card Ω^2 < 2^(5*k) := by
    rw [e,←pow_add,mul_comm 5 k,pow_mul]
    exact Nat.pow_lt_pow_left bits (by decide)
  have small : Nat.card (kernel (⊤ : Subgroup G) (Set.univ:Set Ω)) ≤ N^3 := by
    rw [faithful s room,card_bot]
    exact Nat.pow_pos p
  have a := estimate (p.trans_eq e.symm) (ambient s room) first second small
  rw [e] at a
  exact a.trans_eq (simplify_bound N k)

#print axioms fixity
end SparseAction
end
