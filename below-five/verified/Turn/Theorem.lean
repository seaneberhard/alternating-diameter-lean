import Turn.Abelian

/-!
# Small conjugacy class theorem

The fixed point hypothesis implies faithfulness on the abelian
subgroup. No faithfulness of the ambient action is required.
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
variable {G : Type*} [Group G] {n k d m q : ℕ} [MulAction G (Fin n)]
    {J V W : Subgroup G} {a : G}

theorem cost (few : Few V n m) (low : m < n) : Nat.card V ≤ 2^(n^2) := by
  let read := fun a : V => fun i : Fin n => a.val • i
  have inj : Function.Injective read := by
    intro a b e
    by_contra ne
    have t : a.val⁻¹*b.val ≠ 1 := fun h => ne (Subtype.ext (inv_mul_eq_one.mp h))
    have full : univ ⊆ fixedLetters (a.val⁻¹*b.val) n := by
      intro i _
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [mul_smul,inv_smul_eq_iff]
      exact (congrFun e i).symm
    have bound := (card_le_card full).trans (few _ (V.mul_mem (V.inv_mem a.property) b.property) t)
    rw [card_univ,Fintype.card_fin] at bound
    exact low.not_ge bound
  have c := Nat.card_le_card_of_injective read inj
  rw [Nat.card_fun,Nat.card_fin] at c
  rw [pow_two,pow_mul]
  exact c.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)

theorem normalizer_bound [Finite G] [IsMulCommutative V]
    (nor : J ≤ normalizer (V:Set G)) (few : Few V n m) (ne : V ≠ ⊥)
    (low : m < n) (avoid : n^2*m^k < n^k) (hk : 0 < k) (limit : n^(6*k+4) < 2^d) :
    ∃ x ∈ V, x ≠ 1 ∧ Nat.card (conjugates J x) ≤ n^(3*d+1) :=
  abelian nor few ne low avoid hk (cost few low) limit

#print axioms normalizer_bound
end Turn
end
