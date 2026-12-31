import PrimeCounts.Sum

/-!
# The permutation representation of a setwise stabilizer

Work in the ambient alternating group. This makes displacement bounds
on the original elements independent of the choice of block.
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}

def keep (J : Subgroup (A n)) (I : Finset (Fin n)) : Subgroup (A n) where
  carrier := {g | g ∈ J ∧ ∀ z, z ∈ I ↔ g.val z ∈ I}
  one_mem' := ⟨J.one_mem,fun _ => Iff.rfl⟩
  mul_mem' := by
    rintro g h ⟨a,s⟩ ⟨b,t⟩
    exact ⟨J.mul_mem a b,fun z => (t z).trans (s _)⟩
  inv_mem' := by
    rintro g ⟨a,s⟩
    refine ⟨J.inv_mem a,fun z => ?_⟩
    change z ∈ I ↔ g.val.symm z ∈ I
    simpa only [apply_symm_apply] using (s (g.val.symm z)).symm

theorem mem_keep : g ∈ keep J I ↔ g ∈ J ∧ ∀ z, z ∈ I ↔ g.val z ∈ I := Iff.rfl

theorem keep_of_image (hg : g ∈ J) (im : I.image g.val = I) : g ∈ keep J I := by
  refine ⟨hg,fun z => ⟨?_,?_⟩⟩
  · intro h
    exact im ▸ mem_image_of_mem g.val h
  intro h
  rw [←im] at h
  obtain ⟨y,hy,e⟩ := mem_image.mp h
  exact g.val.injective e ▸ hy

theorem keep_cell (u : Normal J H) (v : Normal J K) (hg : g ∈ J)
    (inside : g.val x ∈ cell H K x) : g ∈ keep J (cell H K x) :=
  keep_of_image hg ((u.mapping v hg).trans ((partition_cell H K).2 x _ inside))

theorem stable (J : Subgroup (A n)) (I : Finset (Fin n)) : Respect (keep J I) I :=
  fun _ h z => ((mem_keep.mp h).2 z).mp

def action (J : Subgroup (A n)) (I : Finset (Fin n)) : keep J I →* Perm I :=
  Families.onPoints (stable J I)

theorem value (u : keep J I) (x : I) :
    (action J I u x).val = u.val.val x.val := rfl

def translations (H J : Subgroup (A n)) (I : Finset (Fin n)) :=
  (H.subgroupOf (keep J I)).map (action J I)

theorem member {w : Perm I} :
    w ∈ translations H J I ↔ ∃ u : keep J I, u.val ∈ H ∧ action J I u = w := Iff.rfl

theorem normal_action (u : Normal J H) (w : keep J I) :
    action J I w ∈ Subgroup.normalizer (translations H J I : Set (Perm I)) := by
  apply Subgroup.mem_normalizer_iff.mpr
  have forward (t : keep J I) (z : Perm I) (h : z ∈ translations H J I) :
      action J I t * z * (action J I t)⁻¹ ∈ translations H J I := by
    obtain ⟨r,hr,rfl⟩ := member.mp h
    exact member.mpr ⟨t*r*t⁻¹,u _ (mem_keep.mp t.property).1 _ hr,by rw [map_mul,map_mul,map_inv]⟩
  intro z
  refine ⟨forward w z,fun h => ?_⟩
  simpa [mul_assoc] using forward w⁻¹ _ h

#print axioms normal_action
end RegularCells
end
