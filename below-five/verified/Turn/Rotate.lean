import Turn.Third
import Mathlib.Algebra.Group.Action.Prod

/-!
# A large orbit on ordered triples admits cyclic rotation
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
    {X Y : Set Ω} {U J H V R : Subgroup G} {x y z : Ω} {b q n k d : ℕ}

variable [Finite G] [Finite Ω]

omit [Finite G] [Finite Ω] in
theorem third_pin (H : Subgroup G) (x y z : Ω) :
    pin H (x,y,z) = three H x y z := by
  ext g
  simp only [three,mem_pin,Prod.smul_mk,Prod.mk.injEq]
  tauto

omit [Finite Ω] in
theorem third_size (H : Subgroup G) (x y z : Ω) :
    Nat.card (orbit H (x,y,z)) = Nat.card (orbit H x) *
      Nat.card (orbit (pin H x) y) * Nat.card (orbit (pin (pin H x) y) z) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (pin H (x,y,z)) from Nat.card_pos)
  rw [record,third_pin,mul_assoc _ (Nat.card (orbit (pin (pin H x) y) z)),
    record,mul_assoc,record,record]

omit [Finite G] in
theorem rotate (hy : y ∈ orbit H x) (hz : z ∈ orbit H x)
    (big : Nat.card (orbit H x)^3 < 2*Nat.card (orbit H (x,y,z))) :
    ∃ a ∈ H, a • x = y ∧ a • y = z ∧ a • z = x := by
  let Y := orbit H x
  let Z := Y ×ˢ Y ×ˢ Y
  let T := orbit H (x,y,z)
  let R := fun t : Ω × Ω × Ω => (t.2.1,t.2.2,t.1)
  have inj : Function.Injective R := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp only [R,Prod.mk.injEq] at h ⊢
    tauto
  have cover : (R '' T) ∪ T ⊆ Z := by
    have t : T ⊆ Z := by
      rintro _ ⟨g,rfl⟩
      have inv := orbital_stable H x g.val g.property
      exact ⟨inv _ (mem_orbit_self _),inv _ hy,inv _ hz⟩
    apply Set.union_subset _ t
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨(t hw).2.1,(t hw).2.2,(t hw).1⟩
  have inter : ¬Disjoint (R '' T) T := by
    intro sep
    have b := Set.ncard_le_ncard cover
    rw [Set.ncard_union_eq sep,Set.ncard_image_of_injective _ inj,←two_mul] at b
    have eq : Z.ncard = Nat.card Y^3 := by
      rw [show Z = Y ×ˢ Y ×ˢ Y from rfl,Set.ncard_prod,Set.ncard_prod]
      change Nat.card Y * (Nat.card Y * Nat.card Y) = _
      ring
    exact big.not_ge (b.trans_eq eq)
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,⟨b,h⟩⟩ := Set.not_disjoint_iff.mp inter
  change (b.val • x,b.val • y,b.val • z) = (a.val • y,a.val • z,a.val • x) at h
  simp only [Prod.mk.injEq] at h
  exact ⟨_,H.mul_mem (H.inv_mem a.property) b.property,by
    simp [mul_smul,h.1,h.2.1,h.2.2]⟩

#print axioms third_size
#print axioms rotate
end Turn
end
