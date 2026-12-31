import Intersections.Basis

/-!
# The chart on all large intersection blocks
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies
open scoped Classical
noncomputable section
namespace Intersections
variable {n k m : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}

open Pinned

def blocks (H K : Subgroup (A n)) (m : ℕ) :=
  (univ.image (cell H K)).filter (fun Z => m ≤ Z.card)

theorem mem_blocks : X ∈ blocks H K m ↔ (∃ x, cell H K x = X) ∧ m ≤ X.card := by
  simp [blocks]

theorem contains (h : X ∈ blocks H K m) : X.Nonempty := by
  obtain ⟨x,rfl⟩ := (mem_blocks.mp h).1
  exact ⟨x,(partition_cell H K).1 x⟩

theorem separate (h : X ∈ blocks H K m) (t : Y ∈ blocks H K m)
    (x₁ : x ∈ X) (x₂ : x ∈ Y) : X=Y := by
  obtain ⟨i,rfl⟩ := (mem_blocks.mp h).1
  obtain ⟨j,rfl⟩ := (mem_blocks.mp t).1
  exact ((partition_cell H K).2 i _ x₁).symm.trans ((partition_cell H K).2 j _ x₂)

theorem transformed (u : Normal J H) (v : Normal J K) (hg : g ∈ J) (h : X ∈ blocks H K m) :
    X.image g.val ∈ blocks H K m := by
  obtain ⟨⟨x,rfl⟩,size⟩ := mem_blocks.mp h
  exact mem_blocks.mpr ⟨⟨_,(u.mapping v hg).symm⟩,by rwa [card_image_of_injective _ g.val.injective]⟩

@[instance_reducible] def byBlocks (u : Normal J H) (v : Normal J K) (m : ℕ) :
    MulAction J (blocks H K m) where
  smul g i := ⟨i.val.image g.val.val,transformed u v g.property i.property⟩
  one_smul i := by
    apply Subtype.ext
    change i.val.image id = i.val
    rw [image_id]
  mul_smul a b i := by
    apply Subtype.ext
    change i.val.image (a.val.val ∘ b.val.val) = (i.val.image b.val.val).image a.val.val
    rw [image_image]

def blockMap (u : Normal J H) (v : Normal J K) (m : ℕ) : J →* Perm (blocks H K m) :=
  let _ := byBlocks u v m
  MulAction.toPermHom J (blocks H K m)

def chart (u : Normal J H) (v : Normal J K) (c : Across H K)
    (m i e : ℕ) (high : n < 2^i) (cost : i+1 ≤ e) :
    Chart (fun X : blocks H K m => (X.val:Set (Fin n))) J (blockMap u v m) e where
  key X := (contains X.property).choose
  within X := (contains X.property).choose_spec
  separate := by
    intro X Y ne
    exact Set.disjoint_left.mpr fun _ p q => ne (Subtype.ext (separate X.property Y.property p q))
  correct := by
    intro g X x
    change x ∈ X.val ↔ g.val.val x ∈ X.val.image g.val.val
    refine ⟨mem_image_of_mem _,?_⟩
    intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact g.val.val.injective e ▸ hy
  localBasis := by
    intro X
    obtain ⟨x,e⟩ := (mem_blocks.mp X.property).1
    rw [←e]
    exact basis c u x i _ high cost

#print axioms chart
end Intersections
end
