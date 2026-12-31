import SmallAction.Keep

/-!
# Paired orbits and a swap

An orbit of a point stabilizer on more than half of a transitive
set must equal its paired orbit. The two have equal size by counting
ordered pairs. The same inequality keeps the large orbit invariant
under any larger point stabilizer normalizing the smaller one.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {X Y W : Set Ω} {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

variable [Finite Ω]

theorem overlap {g : G} (l : ∀ z ∈ X, g • z ∈ Y) (r : W ⊆ Y)
    (big : Nat.card Y < Nat.card X + Nat.card W) : ∃ z ∈ X, g • z ∈ W := by
  let f : Ω → Ω := fun z => g • z
  have inj : Function.Injective f := MulAction.injective g
  by_contra! no
  have sep : Disjoint (f '' X) W := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ hw
    exact no z hz hw
  have sub : (f '' X) ∪ W ⊆ Y := Set.union_subset (Set.image_subset_iff.mpr l) r
  have s := Set.ncard_le_ncard sub
  rw [Set.ncard_union_eq sep,Set.ncard_image_of_injective _ inj] at s
  exact big.not_ge s

theorem orbit_pos (H : Subgroup G) (x : Ω) : 0 < Nat.card (orbit H x) :=
  Nat.card_pos_iff.mpr ⟨⟨⟨x,mem_orbit_self _⟩⟩,inferInstance⟩

theorem unique_large (stableY : stable J Y) (sub : H ≤ J) (ab : ⁅J,J⁆ ≤ H)
    (m : y ∈ Y) (big : Nat.card Y < 2*Nat.card (orbit H y)) :
    orbit J y = orbit H y := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    have i := (stableY.sub sub).orbit_sub m
    obtain ⟨z,hz,t⟩ := overlap (g:=g.val) (fun z h => stableY _ g.property z (i h)) i
      (by rwa [←two_mul])
    have j := orbit_normal (normal_in sub ab) g.property z hz
    have eq : orbit H (g.val • y) = orbit H y := (orbit_eq_iff.mpr j).symm.trans
      (orbit_eq_iff.mpr t)
    exact orbit_eq_iff.mp eq
  · rintro _ ⟨g,rfl⟩
    exact ⟨⟨g.val,sub g.property⟩,rfl⟩

variable [Finite G]

theorem paired (m : y ∈ orbit H x) :
    Nat.card (orbit (pin H x) y) = Nat.card (orbit (pin H y) x) := by
  have same : Nat.card (pin H x) = Nat.card (pin H y) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (orbit H x) from orbit_pos H x)
    rw [record,←orbit_eq_iff.mpr m,record]
  have swap : pin (pin H x) y = pin (pin H y) x := by
    ext g
    simp only [mem_pin]
    tauto
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (pin (pin H x) y) from Nat.card_pos)
  rw [record,swap,record,same]

theorem swapping (m : y ∈ orbit H x)
    (big : Nat.card (orbit H x) < 2*Nat.card (orbit (pin H x) y)) :
    ∃ g ∈ H, g • x = y ∧ g • y = x := by
  obtain ⟨a,e⟩ := (mem_orbit_iff).mp m
  have eq : a.val • x = y := e
  have h := orbital_stable H x
  have i := (h.sub (pin_le H x)).orbit_sub m
  have j := (h.sub (pin_le H y)).orbit_sub (mem_orbit_self x)
  obtain ⟨z,⟨s,rfl⟩,⟨t,ht⟩⟩ := overlap (g:=a.val) (X:=orbit (pin H x) y)
    (fun z hz => h _ a.property z (i hz)) j (by rw [←paired m,←two_mul]; exact big)
  have z : t.val • x = a.val • (s.val • y) := ht
  refine ⟨t.val⁻¹*(a.val*s.val),H.mul_mem (H.inv_mem t.property.1)
    (H.mul_mem a.property s.property.1),?_,?_⟩
  · rw [mul_smul,mul_smul,show s.val • x=x from s.property.2,eq]
    exact (congrArg (t.val⁻¹ • ·) (show t.val • y=y from t.property.2).symm).trans
      (inv_smul_smul t.val _)
  · rw [mul_smul,mul_smul,←z,inv_smul_smul]

#print axioms unique_large
#print axioms swapping
end SparseAction
end
