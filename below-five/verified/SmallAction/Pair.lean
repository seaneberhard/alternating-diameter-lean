import SmallAction.Keep

/-!
# Adding a two-element quotient

Fix x and y individually in the normal subgroup, and allow a
swap in the larger one. The new quotient is still abelian.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {X Y W : Set Ω} {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

def duo (J : Subgroup G) (x y : Ω) : Subgroup G where
  carrier := {g | g ∈ J ∧ ((g • x = x ∧ g • y = y) ∨ (g • x = y ∧ g • y = x))}
  one_mem' := ⟨J.one_mem,.inl ⟨one_smul _ _,one_smul _ _⟩⟩
  mul_mem' := by
    rintro g h ⟨a,s⟩ ⟨b,t⟩
    refine ⟨J.mul_mem a b,?_⟩
    rcases s with ⟨p,q⟩|⟨p,q⟩ <;> rcases t with ⟨r,u⟩|⟨r,u⟩ <;>
      simp [mul_smul,p,q,r,u]
  inv_mem' := by
    rintro g ⟨a,s⟩
    refine ⟨J.inv_mem a,?_⟩
    rcases s with ⟨p,q⟩|⟨p,q⟩
    · exact Or.inl ⟨inv_smul_eq_iff.mpr p.symm,inv_smul_eq_iff.mpr q.symm⟩
    · exact Or.inr ⟨inv_smul_eq_iff.mpr q.symm,inv_smul_eq_iff.mpr p.symm⟩

theorem duo_le (J : Subgroup G) (x y : Ω) : duo J x y ≤ J := fun _ h => h.1

theorem pin_pair (J : Subgroup G) (x y : Ω) : pin (pin J x) y ≤ duo J x y :=
  fun _ h => ⟨h.1.1,.inl ⟨h.1.2,h.2⟩⟩

theorem duo_ab (ab : ⁅J,J⁆ ≤ H) (x y : Ω) : ⁅duo J x y,duo J x y⁆ ≤ pin (pin H x) y := by
  apply commutator_le.mpr
  intro g hg t ht
  have m := ab (commutator_mem_commutator (duo_le _ _ _ hg) (duo_le _ _ _ ht))
  rw [mem_pin,mem_pin,and_iff_right m]
  rw [commutatorElement_def]
  rcases hg.2 with ⟨a,b⟩|⟨a,b⟩ <;> rcases ht.2 with ⟨c,d⟩|⟨c,d⟩ <;>
    simp [mul_smul,inv_smul_eq_iff.mpr a.symm,inv_smul_eq_iff.mpr b.symm,
      inv_smul_eq_iff.mpr c.symm,inv_smul_eq_iff.mpr d.symm,a,b,c,d]

variable [Finite G]

theorem pair_gain (sub : H ≤ J) (ne : x ≠ y)
    (swap : ∃ g ∈ H, g • x = y ∧ g • y = x) :
    2*(pin (pin H x) y).relIndex (pin (pin J x) y) ≤
      (pin (pin H x) y).relIndex (duo J x y) := by
  have large : pin (pin J x) y ≠ duo J x y := by
    intro eq
    obtain ⟨g,hg,p,q⟩ := swap
    have mem : g ∈ pin (pin J x) y := eq.ge ⟨sub hg,.inr ⟨p,q⟩⟩
    exact ne ((show g • x=x from mem.1.2).symm.trans p)
  let K := pin (pin J x) y
  have one : K.relIndex (duo J x y) ≠ 1 :=
    fun h => large (le_antisymm (pin_pair _ _ _) (relIndex_eq_one.mp h))
  have z : K.relIndex (duo J x y) ≠ 0 := rel_ne
  have low : 2 ≤ K.relIndex (duo J x y) := by omega
  rw [mul_comm,←relIndex_mul_relIndex _ _ _ (pin_sub (pin_sub sub x) y) (pin_pair _ _ _)]
  exact Nat.mul_le_mul_left _ low

#print axioms duo_ab
#print axioms pair_gain
end SparseAction
end
