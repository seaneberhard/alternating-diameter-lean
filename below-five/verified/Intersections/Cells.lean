import Copies.Result

/-!
# The common refinement of two orbit partitions

The base-size argument only uses commutation and normality. It does
not require a presentation of the group induced on an intersection.
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies
open scoped Classical
noncomputable section
namespace Intersections
variable {n k m : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}

def cell (H K : Subgroup (A n)) (x : Fin n) := orbit H x ∩ orbit K x

theorem partition_cell (H K : Subgroup (A n)) : partition (cell H K) := by
  refine ⟨fun i => mem_inter.mpr ⟨(parts H).1 i,(parts K).1 i⟩,?_⟩
  intro i j h
  obtain ⟨h₁,h₂⟩ := mem_inter.mp h
  rw [cell,cell,(parts H).2 _ _ h₁,(parts K).2 _ _ h₂]

def Normal (J H : Subgroup (A n)) := ∀ g ∈ J, ∀ a ∈ H, g*a*g⁻¹ ∈ H

theorem normal (U : Set (A n)) (a : A n) :
    Normal (Subgroup.closure U) (ShortNormal.span U a) := by
  intro g hg b hb
  unfold ShortNormal.span at hb ⊢
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨u,hu,y,e,rfl⟩ := hx
    apply Subgroup.subset_closure
    exact ⟨g*u,Subgroup.mul_mem _ hg hu,y,e,by simp only [mul_inv_rev,mul_assoc]⟩
  | one => simp
  | mul x y _ _ p q =>
    convert Subgroup.mul_mem _ p q using 1
    simp [mul_assoc]
  | inv x _ p =>
    convert Subgroup.inv_mem _ p using 1
    simp [mul_assoc]

theorem Normal.move (u : Normal J H) (hg : g ∈ J) (hy : y ∈ orbit H x) :
    g.val y ∈ orbit H (g.val x) := by
  obtain ⟨a,ha,rfl⟩ := (mem_orbit _ _ _).mp hy
  refine (mem_orbit _ _ _).mpr ⟨_,u g hg a ha,?_⟩
  change g.val (a.val (g.val.symm (g.val x))) = _
  rw [g.val.symm_apply_apply]

theorem Normal.mapping (u : Normal J H) (v : Normal J K) (hg : g ∈ J) :
    (cell H K x).image g.val = cell H K (g.val x) := by
  ext y
  rw [mem_image,cell,cell,mem_inter]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨u.move hg (mem_inter.mp hz).1,v.move hg (mem_inter.mp hz).2⟩
  rintro ⟨s,t⟩
  refine ⟨g.val.symm y,?_,g.val.apply_symm_apply _⟩
  have h : (g⁻¹).val (g.val x) = x := g.val.symm_apply_apply _
  exact mem_inter.mpr ⟨h ▸ u.move (J.inv_mem hg) s,h ▸ v.move (J.inv_mem hg) t⟩

theorem send (c : Across H K) (ha : a ∈ H) (hy : a.val x ∈ cell H K x)
    (hz : z ∈ cell H K x) : a.val z ∈ cell H K x := by
  obtain ⟨u,v⟩ := mem_inter.mp hz
  refine mem_inter.mpr ⟨Respect.whole H x a ha z u,?_⟩
  have step : a.val z ∈ (orbit K x).image a.val := mem_image_of_mem _ v
  rwa [c.flip.translate ha,(parts K).2 x _ (mem_inter.mp hy).2] at step

theorem transfer (c : Across H K) (u : Normal J H) (hg : g ∈ J) (ha : a ∈ H)
    (hz : z ∈ orbit K x) (fix : g.val z = z) (fx : g.val x = x)
    (eq : g.val (a.val z) = a.val z) : g.val (a.val x) = a.val x := by
  let w := g*a*g⁻¹
  have member : w ∈ H := u _ hg _ ha
  have first : w.val z = a.val z := by
    change g.val (a.val (g.val.symm z)) = _
    rw [show g.val.symm z = z by rw [Equiv.symm_apply_eq,fix],eq]
  have h : x ∈ orbit K z := by rw [(parts K).2 x z hz]; exact (parts K).1 x
  obtain ⟨b,hb,e⟩ := (mem_orbit _ _ _).mp h
  have acts : w.val x = a.val x := by
    rw [← e]
    change (w*b).val z = (a*b).val z
    rw [c _ member _ hb,c _ ha _ hb]
    exact congrArg b.val first
  change g.val (a.val (g.val.symm x)) = _ at acts
  rwa [show g.val.symm x = x by rw [Equiv.symm_apply_eq,fx]] at acts

#print axioms Normal.mapping
#print axioms transfer
end Intersections
end
