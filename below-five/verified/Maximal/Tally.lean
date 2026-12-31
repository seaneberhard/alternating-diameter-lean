import Maximal.Peak
import Mathlib.Tactic.Ring

/-!
# A finite pairing counted in rows and columns

If every nonzero row and column of a multiplicative pairing has
the same image Z, the two radicals have equal index. The count
uses no classification of abelian groups.
-/
open Finset
open Subgroup
open scoped Classical
noncomputable section
namespace SparseAction
universe u
variable {G : Type u} [Group G] [Finite G]

variable {M N : Type*} [Group M] [Group N] [Fintype M] [Fintype N]

theorem tally (Z : Subgroup G) (C : Subgroup M) (p : M → N →* G)
    (triv : ∀ x ∈ C, ∀ y, p x y = 1)
    (onto : ∀ x ∉ C, (p x).range = Z) :
    (∑ x : M, ∑ y : N, if p x y = 1 then (1:ℕ) else 0) * Nat.card Z =
      Nat.card M * Nat.card N + Nat.card C * Nat.card N * (Nat.card Z-1) := by
  have c : (∑ x : M, if x ∈ C then (1:ℕ) else 0) = Nat.card C := by
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have step (x : M) :
      (∑ y : N, if p x y = 1 then (1:ℕ) else 0)*Nat.card Z =
      Nat.card N+(if x ∈ C then (1:ℕ) else 0)*Nat.card N*(Nat.card Z-1) := by
    by_cases h : x ∈ C
    · simp only [triv _ h,ite_true,sum_const,card_univ,smul_eq_mul,mul_one,one_mul,
        ite_eq_left h,←Nat.card_eq_fintype_card]
      have z : Nat.card Z = Nat.card Z - 1 + 1 := (Nat.sub_add_cancel Nat.card_pos).symm
      conv => lhs; rw [z]
      ring
    · have eq : (∑ y : N, if p x y = 1 then (1:ℕ) else 0) = Nat.card (p x).ker := by
        simp [Nat.card_eq_fintype_card,Fintype.card_subtype,MonoidHom.mem_ker]
      rw [eq,ite_eq_right h,zero_mul,zero_mul,add_zero,←onto x h,card_ker_mul_card_range]
  rw [sum_mul]
  simp_rw [step]
  rw [sum_add_distrib,←sum_mul,←sum_mul,c,sum_const,card_univ,smul_eq_mul,
    ←Nat.card_eq_fintype_card]

theorem pairing (Z : Subgroup G) (big : 1 < Nat.card Z)
    (C : Subgroup M) (D : Subgroup N) (p : M → N →* G) (q : N → M →* G)
    (symm : ∀ x y, p x y = 1 ↔ q y x = 1)
    (c : ∀ x ∈ C, ∀ y, p x y = 1)
    (r : ∀ x ∉ C, (p x).range = Z)
    (d : ∀ x ∈ D, ∀ y, q x y = 1)
    (s : ∀ x ∉ D, (q x).range = Z) :
    Nat.card C * Nat.card N = Nat.card D * Nat.card M := by
  have h := tally Z C p c r
  simp_rw [symm] at h
  rw [sum_comm,tally Z D q d s,mul_comm (Nat.card N) (Nat.card M)] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < Nat.card Z-1) (Nat.add_left_cancel h.symm)

#print axioms pairing
end SparseAction
end
