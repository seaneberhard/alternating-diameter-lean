import Merge.Merge
import Merge.Rules

/-!
# The geometry of a family of blocks

The nodes have two possibly different sets of moves. The larger of
these defines the geometry. We describe a move by its action on letters,
so that the conclusion fixes each block pointwise.
-/

open Finset Ten.LocalBreak ShortNormal
open scoped Classical
noncomputable section
namespace WeightedTree
variable {n : ℕ} {α : Type*} {B : α → Set (Fin n)}
    {x y z : α} {g u : A n} {W S : Set (A n)} {H : Subgroup (A n)} {i j : ℕ}

def sends (B : α → Set (Fin n)) (g : A n) (x y : α) :=
  ∀ t, t ∈ B x ↔ g.val t ∈ B y

theorem sends.self (B : α → Set (Fin n)) (x : α) : sends B 1 x x := fun _ => Iff.rfl

theorem sends.back (p : sends B g x y) : sends B g⁻¹ y x := by
  intro t
  change t ∈ B y ↔ g.val.symm t ∈ B x
  rw [p (g.val.symm t),g.val.apply_symm_apply]

theorem sends.next (p : sends B g x y) (q : sends B u y z) : sends B (u*g) x z :=
  fun t => (p t).trans (q _)

def action (B : α → Set (Fin n)) (W : Set (A n)) :=
  ∀ g ∈ Subgroup.closure W, ∀ x, ∃ y, sends B g x y

variable [Fintype α]

def component (B : α → Set (Fin n)) (W : Set (A n)) (x : α) : Finset α :=
  univ.filter fun y => ∃ g ∈ Subgroup.closure W, sends B g x y

def disk (B : α → Set (Fin n)) (W : Set (A n)) (x : α) (i : ℕ) : Finset α :=
  univ.filter fun y => ∃ g, Path W i g ∧ sends B g x y

theorem component_mem : y ∈ component B W x ↔ ∃ g ∈ Subgroup.closure W, sends B g x y :=
  (mem_filter.trans (and_iff_right (mem_univ y)))

theorem disk_mem : y ∈ disk B W x i ↔ ∃ g, Path W i g ∧ sends B g x y :=
  (mem_filter.trans (and_iff_right (mem_univ y)))

theorem component_part (B : α → Set (Fin n)) (W : Set (A n)) :
    partition (component B W) := by
  refine ⟨fun x => component_mem.mpr ⟨1,Subgroup.one_mem _,sends.self B x⟩,?_⟩
  intro x y hy
  obtain ⟨u,hu,xy⟩ := component_mem.mp hy
  ext z
  rw [component_mem,component_mem]
  constructor
  · rintro ⟨v,hv,yz⟩
    exact ⟨_,Subgroup.mul_mem _ hv hu,xy.next yz⟩
  · rintro ⟨v,hv,xz⟩
    exact ⟨_,Subgroup.mul_mem _ hv (Subgroup.inv_mem _ hu),xy.back.next xz⟩

theorem disk_self : x ∈ disk B W x i :=
  disk_mem.mpr ⟨1,Path.zero.mono (Nat.zero_le _),sends.self _ _⟩

theorem disk_sub : disk B W x i ⊆ component B W x := by
  intro y hy
  obtain ⟨g,p,h⟩ := disk_mem.mp hy
  exact component_mem.mpr ⟨g,p.mem,h⟩

theorem disk_mono (le : i ≤ j) : disk B W x i ⊆ disk B W x j := by
  intro y hy
  obtain ⟨g,p,h⟩ := disk_mem.mp hy
  exact disk_mem.mpr ⟨g,p.mono le,h⟩

theorem disk_nest (sm : S ⊆ W) (hy : y ∈ disk B W x i) : disk B S y j ⊆ disk B W x (i+j) := by
  intro z hz
  obtain ⟨u,hu,xy⟩ := disk_mem.mp hy
  obtain ⟨v,hv,yz⟩ := disk_mem.mp hz
  have path : Path W j v := by
    obtain ⟨w,f,l,t⟩ := hv
    exact ⟨w,fun a ha => sm (f a ha),l,t⟩
  exact disk_mem.mpr ⟨_,(path.append hu).mono (by omega),xy.next yz⟩

def letters (B : α → Set (Fin n)) (X : Set α) : Set (Fin n) :=
  {t | ∃ x ∈ X, t ∈ B x}

omit [Fintype α] in
theorem letters_mono {X Y : Set α} (sub : X ⊆ Y) : letters B X ⊆ letters B Y := by
  rintro _ ⟨x,hx,h⟩
  exact ⟨x,sub hx,h⟩

omit [Fintype α] in
theorem letters_union (B : α → Set (Fin n)) (X Y : Set α) :
    letters B (X ∪ Y) = letters B X ∪ letters B Y := by
  ext z
  constructor
  · rintro ⟨x,hx,h⟩
    exact hx.elim (fun a => Or.inl ⟨x,a,h⟩) (fun a => Or.inr ⟨x,a,h⟩)
  · rintro (⟨x,hx,h⟩|⟨x,hx,h⟩)
    · exact ⟨x,Or.inl hx,h⟩
    · exact ⟨x,Or.inr hx,h⟩

theorem stable_of_full (act : action B W) (le : H ≤ Subgroup.closure W)
    {X : Set α} (f : full (component B W) X) : stable H (letters B X) := by
  rintro g hg t ⟨x,hx,h⟩
  obtain ⟨y,m⟩ := act g (le hg) x
  exact ⟨y,f x hx (component_mem.mpr ⟨_,le hg,m⟩),(m t).mp h⟩

theorem fill_component (act : action B W) (symm : ∀ g ∈ W, g⁻¹ ∈ W)
    (closed : Subgroup.closure (ShortNormal.orbit W {g}) = stage W {g} i)
    (near : fixes g (letters B (disk B W x i))) :
    fixes g (letters B (component B W x)) := by
  have small : fixes g (around W (B x) i) := by
    rintro _ ⟨v,hv,t,ht,rfl⟩
    obtain ⟨y,m⟩ := act _ hv.mem x
    exact near _ ⟨y,disk_mem.mpr ⟨v,hv,m⟩,(m t).mp ht⟩
  have far := fixAll symm closed small
  rintro z ⟨y,hy,hz⟩
  obtain ⟨v,hv,m⟩ := component_mem.mp hy
  exact far z ⟨v,hv,v.val.symm z,(m.back z).mp hz,v.val.apply_symm_apply z⟩

#print axioms fill_component
end WeightedTree
end

