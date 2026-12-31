import SmallAction.Station
import CoprimeOrbit.Sylow

/-!
# A quotient of order three from a cyclically ordered triple
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
    {X Y : Set Ω} {U J H V R : Subgroup G} {x y z : Ω} {b q n k d : ℕ}

def trio (J : Subgroup G) (x y z : Ω) : Subgroup G where
  carrier := {g | g ∈ J ∧ ((g • x = x ∧ g • y = y ∧ g • z = z) ∨
    (g • x = y ∧ g • y = z ∧ g • z = x) ∨ (g • x = z ∧ g • y = x ∧ g • z = y))}
  one_mem' := ⟨J.one_mem,.inl ⟨one_smul _ _,one_smul _ _,one_smul _ _⟩⟩
  mul_mem' := by
    rintro g h ⟨a,s⟩ ⟨b,t⟩
    refine ⟨J.mul_mem a b,?_⟩
    rcases s with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩ <;>
      rcases t with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;> simp [mul_smul,p,q,r,u,v,w]
  inv_mem' := by
    rintro g ⟨a,s⟩
    refine ⟨J.inv_mem a,?_⟩
    rcases s with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩ <;>
      simp [inv_smul_eq_iff,p,q,r]

abbrev three (J : Subgroup G) (x y z : Ω) := pin (pin (pin J x) y) z

theorem trio_le (J : Subgroup G) (x y z : Ω) : trio J x y z ≤ J := fun _ h => h.1

theorem pin_trio (J : Subgroup G) (x y z : Ω) : three J x y z ≤ trio J x y z :=
  fun _ h => ⟨h.1.1.1,.inl ⟨h.1.1.2,h.1.2,h.2⟩⟩

theorem trio_ab (ab : ⁅J,J⁆ ≤ H) (x y z : Ω) :
    ⁅trio J x y z,trio J x y z⁆ ≤ three H x y z := by
  apply commutator_le.mpr
  intro g hg t ht
  have m := ab (commutator_mem_commutator (trio_le _ _ _ _ hg) (trio_le _ _ _ _ ht))
  rw [three,mem_pin,mem_pin,mem_pin,and_iff_right m,commutatorElement_def]
  rcases hg.2 with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rcases ht.2 with ⟨d,e,f⟩|⟨d,e,f⟩|⟨d,e,f⟩ <;>
    simp [mul_smul,inv_smul_eq_iff.mpr a.symm,inv_smul_eq_iff.mpr b.symm,
      inv_smul_eq_iff.mpr c.symm,inv_smul_eq_iff.mpr d.symm,
      inv_smul_eq_iff.mpr e.symm,inv_smul_eq_iff.mpr f.symm,a,b,c,d,e,f]

def Killed (J H : Subgroup G) (q : ℕ) := ∀ a ∈ J, a^q ∈ H

theorem Killed.pin_step (h : Killed J H q) (x : Ω) : Killed (pin J x) (pin H x) q := by
  intro g hg
  exact ⟨h _ hg.1,(stabilizer G x).pow_mem hg.2 q⟩

theorem Killed.two_step (h : Killed J H 2) (x y : Ω) :
    Killed (duo J x y) (pin (pin H x) y) 2 := by
  intro g hg
  rw [mem_pin,mem_pin,and_iff_right (h _ hg.1)]
  rcases hg.2 with ⟨a,b⟩|⟨a,b⟩ <;> simp [pow_two,mul_smul,a,b]

theorem Killed.three_step (h : Killed J H 3) (x y z : Ω) :
    Killed (trio J x y z) (three H x y z) 3 := by
  intro g hg
  rw [three,mem_pin,mem_pin,mem_pin,and_iff_right (h _ hg.1)]
  rcases hg.2 with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> simp [pow_succ,mul_smul,a,b,c]

#print axioms trio_ab
#print axioms Killed.three_step
end Turn
end
