import Turn.Class

/-!
# A small orbit in every nontrivial abelian subgroup

The whole ambient group may be arbitrary. The normalizer acts on
the subgroup, and the fixed point hypothesis concerns only its
nonidentity elements.
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
variable {G : Type*} [Group G] {n k d m q : ℕ} [MulAction G (Fin n)]
    {J V W : Subgroup G} {a : G}

def involutions (V : Subgroup G) [IsMulCommutative V] : Subgroup G where
  carrier := {a | a ∈ V ∧ a^2 = 1}
  one_mem' := ⟨V.one_mem,one_pow _⟩
  mul_mem' := by
    rintro a b ⟨ha,e⟩ ⟨hb,t⟩
    have c : Commute a b := mem_centralizer_iff.mp (le_centralizer V hb) a ha
    exact ⟨V.mul_mem ha hb,by rw [c.mul_pow,e,t,mul_one]⟩
  inv_mem' := by
    rintro a ⟨ha,e⟩
    exact ⟨V.inv_mem ha,by rw [inv_pow,e,inv_one]⟩

theorem involutions_le (V : Subgroup G) [IsMulCommutative V] : involutions V ≤ V :=
  fun _ h => h.1

theorem involutions_normal [IsMulCommutative V] (nor : J ≤ normalizer (V:Set G)) :
    J ≤ normalizer (involutions V:Set G) := by
  apply le_normalizer_iff.mpr
  intro g hg x hx
  have e := map_pow (MulAut.conj g) x 2
  rw [show x^2 = 1 from hx.2,map_one,MulAut.conj_apply] at e
  exact ⟨le_normalizer_iff.mp nor _ hg _ hx.1,e.symm⟩

variable [Finite G] [IsMulCommutative V]

theorem choose_prime (ne : V ≠ ⊥) (nor : J ≤ normalizer (V:Set G)) :
    ∃ W ≤ V, W ≠ ⊥ ∧ J ≤ normalizer (W:Set G) ∧
      ∃ q : ℕ, (q = 2 ∨ q = 3) ∧ Nat.Coprime q (Nat.card W) := by
  by_cases d : 2 ∣ Nat.card V
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨a,e⟩ := exists_prime_orderOf_dvd_card' 2 d
    refine ⟨involutions V,involutions_le _,?_,involutions_normal nor,3,Or.inr rfl,?_⟩
    · intro bot
      have m : a.val ∈ involutions V :=
        ⟨a.property,by rw [←e,←Subgroup.orderOf_coe a]; exact pow_orderOf_eq_one _⟩
      rw [bot,mem_bot] at m
      have eq : a = 1 := Subtype.ext m
      rw [eq,orderOf_one] at e
      contradiction
    apply (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
    intro h
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨a,t⟩ := exists_prime_orderOf_dvd_card' 3 h
    have p : a^2 = 1 := Subtype.ext a.property.2
    have u := orderOf_dvd_of_pow_eq_one p
    rw [t] at u
    exact (by decide : ¬ 3 ∣ 2) u
  exact ⟨V,le_rfl,ne,nor,2,Or.inl rfl,Nat.prime_two.coprime_iff_not_dvd.mpr d⟩

theorem abelian (nor : J ≤ normalizer (V:Set G)) (few : Few V n m) (ne : V ≠ ⊥)
    (low : m < n) (avoid : Avoid n k m) (hk : 0 < k)
    (small : Nat.card V ≤ 2^(n^2)) (limit : n^(6*k+4) < 2^d) :
    ∃ x ∈ V, x ≠ 1 ∧ Nat.card (conjugates J x) ≤ n^(3*d+1) := by
  obtain ⟨W,sub,non,norm,q,prime,cp⟩ := choose_prime ne nor
  have : IsMulCommutative W := le_centralizer_iff_isMulCommutative.mp
    (sub.trans ((le_centralizer V).trans (centralizer_le sub)))
  have fewW : Few W n m := fun _ h => few _ (sub h)
  obtain ⟨x,hx,e,p⟩ := small_class norm fewW non low avoid hk
    ((card_le_of_le sub).trans small) prime cp limit
  exact ⟨x,sub hx,e,p⟩

#print axioms abelian
end Turn
end
