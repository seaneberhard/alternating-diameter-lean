import Structure.Mean
import Merge.Cover

/-!
# Choosing copies in a joint orbit

For commuting groups H,K all H-orbits in a joint orbit are
K-translates of one another. The same transporter works for
the fixed points of each element of H.
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}

def Across (H K : Subgroup (A n)) := ∀ a ∈ H, ∀ b ∈ K, a*b = b*a

theorem Across.flip (h : Across H K) : Across K H := fun _ v _ u => (h _ u _ v).symm

theorem Across.factor (h : Across H K) (hg : g ∈ H ⊔ K) :
    ∃ a ∈ H, ∃ b ∈ K, a*b = g := by
  rw [Subgroup.sup_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with l|r
    · exact ⟨g,l,1,K.one_mem,mul_one _⟩
    exact ⟨1,H.one_mem,g,r,one_mul _⟩
  | one => exact ⟨1,H.one_mem,1,K.one_mem,one_mul _⟩
  | mul g t _ _ u v =>
    obtain ⟨a,ha,b,hb,rfl⟩ := u
    obtain ⟨c,hc,d,hd,rfl⟩ := v
    exact ⟨a*c,H.mul_mem ha hc,b*d,K.mul_mem hb hd,by
      rw [mul_assoc,←mul_assoc c,h _ hc _ hb]; simp only [mul_assoc]⟩
  | inv g _ u =>
    obtain ⟨a,ha,b,hb,rfl⟩ := u
    exact ⟨a⁻¹,H.inv_mem ha,b⁻¹,K.inv_mem hb,by
      rw [mul_inv_rev,h _ (H.inv_mem ha) _ (K.inv_mem hb)]⟩

theorem parts (H : Subgroup (A n)) : partition (orbit H) := by
  refine ⟨fun x => (mem_orbit _ _ _).mpr ⟨1,H.one_mem,rfl⟩,?_⟩
  intro x y hy
  obtain ⟨g,hg,rfl⟩ := (mem_orbit _ _ _).mp hy
  exact transport hg x

theorem Across.translate (h : Across H K) (hb : b ∈ K) :
    (orbit H x).image b.val = orbit H (b.val x) := by
  ext y
  rw [mem_image,mem_orbit]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (mem_orbit _ _ _).mp hz
    exact ⟨a,ha,congrArg (fun w : A n => w.val x) (h _ ha _ hb)⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨a.val x,(mem_orbit _ _ _).mpr ⟨a,ha,rfl⟩,
    congrArg (fun w : A n => w.val x) (h _ ha _ hb).symm⟩

theorem Across.copy (h : Across H K) (hy : y ∈ orbit (H ⊔ K) x) :
    ∃ b ∈ K, (orbit H x).image b.val = orbit H y := by
  obtain ⟨g,hg,rfl⟩ := (mem_orbit _ _ _).mp hy
  obtain ⟨a,ha,b,hb,rfl⟩ := h.factor hg
  refine ⟨b,hb,(h.translate hb).trans ?_⟩
  exact (transport ha (b.val x)).symm

theorem Across.size (h : Across H K) (hy : y ∈ orbit (H ⊔ K) x) :
    (orbit H y).card = (orbit H x).card := by
  obtain ⟨b,_,e⟩ := h.copy hy
  rw [←e,card_image_of_injective _ b.val.injective]

def Respect (H : Subgroup (A n)) (X : Finset (Fin n)) :=
  ∀ g ∈ H, ∀ x ∈ X, g.val x ∈ X

theorem Respect.iff (s : Respect K T) (hb : b ∈ K) : b.val x ∈ T ↔ x ∈ T := by
  refine ⟨fun a => ?_,s b hb x⟩
  exact (b.val.symm_apply_apply x) ▸ s _ (K.inv_mem hb) _ a

theorem Across.share (h : Across H K) (hy : y ∈ orbit (H ⊔ K) x)
    (s : Respect K T) : (orbit H y ∩ T).card = (orbit H x ∩ T).card := by
  obtain ⟨b,hb,e⟩ := h.copy hy
  have t : orbit H y ∩ T = (orbit H x ∩ T).image b.val := by
    rw [← e]
    ext z
    rw [mem_inter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,a⟩
      exact ⟨u,mem_inter.mpr ⟨hu,(s.iff hb).mp a⟩,rfl⟩
    rintro ⟨u,hu,rfl⟩
    obtain ⟨p,q⟩ := mem_inter.mp hu
    exact ⟨⟨u,p,rfl⟩,(s.iff hb).mpr q⟩
  rw [t,card_image_of_injective _ b.val.injective]

#print axioms Across.factor
#print axioms Across.share
end Copies
end
