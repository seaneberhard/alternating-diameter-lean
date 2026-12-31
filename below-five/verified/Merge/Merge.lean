import Structure.Fixed
import Structure.Budget

/-!
# Merging two pointwise fixed sets

Use the cost D(x) + 2r when the conjugating word costs at most r.
With this convention a merge multiplies the larger budget by at most
four, with no additive error.
-/
open Real Filter Equiv Finset Ten.LocalBreak ShortNormal
open scoped Classical
noncomputable section
namespace WeightedTree
variable {n : ℕ} {a b u : A n} {S : Set (A n)} {H : Subgroup (A n)}
    {X Y : Set (Fin n)} {D : Ten.Law.Gauge (A n)} {r R : ℝ}

def stable (H : Subgroup (A n)) (Z : Set (Fin n)) :=
  ∀ g ∈ H, ∀ z ∈ Z, g.val z ∈ Z

theorem stable.union (hx : stable H X) (hy : stable H Y) : stable H (X ∪ Y) := by
  intro g hg z hz
  exact hz.elim (fun t => Or.inl (hx _ hg _ t)) (fun t => Or.inr (hy _ hg _ t))

theorem stable.region (S : Set (A n)) (X : Set (Fin n)) :
    stable (Subgroup.closure S) (region S X) := by
  rintro g hg _ ⟨v,hv,z,hz,rfl⟩
  exact ⟨g*v,Subgroup.mul_mem _ hg hv,z,hz,rfl⟩

theorem stable.shift (hy : stable H Y) (hu : u ∈ H) (f : fixes b Y) :
    fixes (signal b u) Y := by
  intro z hz
  change u.val (b.val (u.val.symm z)) = z
  rw [f (u.val.symm z) (hy _ (Subgroup.inv_mem _ hu) z hz)]
  exact u.val.apply_symm_apply z

def diff (a b : A n) := (b*a)⁻¹*(a*b)

theorem diff_act (a b : A n) (z : Fin n) :
    (diff a b).val z = z ↔ a.val (b.val z) = b.val (a.val z) := by
  change (b*a).val.symm ((a*b).val z) = z ↔ _
  rw [Equiv.symm_apply_eq]
  rfl

theorem kill_union (hx : stable H X) (hy : stable H Y) (ha : a ∈ H) (hb : b ∈ H)
    (fx : fixes a X) (fy : fixes b Y) : fixes (diff a b) (X ∪ Y) := by
  intro z hz
  rw [diff_act]
  rcases hz with t|t
  · rw [fx _ (hx b hb _ t),fx z t]
  · rw [fy _ (hy a ha _ t),fy z t]

theorem budget (D : Ten.Law.Gauge (A n)) (pr : 0 ≤ r) (v : D.dist u ≤ r)
    (f : D.dist a+2*r ≤ R) (g : D.dist b+2*r ≤ R) :
    D.dist (diff a (signal b u))+2*r ≤ R*4 := by
  let y := signal b u
  have e := D.triangle (y*a)⁻¹ (a*y)
  rw [D.rev] at e
  have p : D.dist y ≤ D.dist b+2*D.dist u := signalBound D _ _
  change D.dist ((y*a)⁻¹*(a*y))+2*r ≤ R*4
  linarith only [e,p,D.triangle a y,D.triangle y a,pr,v,f,g]

def paid (H : Subgroup (A n)) (D : Ten.Law.Gauge (A n)) (r R : ℝ) (Z : Set (Fin n)) :=
  stable H Z ∧ ∃ a ∈ H, a ≠ 1 ∧ fixes a Z ∧ D.dist a + 2*r ≤ R

theorem paid.raise {T : ℝ} (h : paid H D r R X) (e : R ≤ T) : paid H D r T X := by
  obtain ⟨stable,a,mem,ne,fx,size⟩ := h
  exact ⟨stable,a,mem,ne,fx,size.trans e⟩

def test (H : Subgroup (A n)) (D : Ten.Law.Gauge (A n)) (r R : ℝ) :=
  ∀ a ∈ H, ∀ b ∈ H, a ≠ 1 → b ≠ 1 → D.dist a ≤ R → D.dist b ≤ R →
    ∃ u ∈ H, D.dist u ≤ r ∧ a*signal b u ≠ signal b u*a

theorem paid.merge {T : ℝ} (short : test H D r T) (p : 0 ≤ r) (room : R ≤ T)
    (x : paid H D r R X) (y : paid H D r R Y) : paid H D r (R*4) (X ∪ Y) := by
  obtain ⟨sx,a,ha,na,fx,da⟩ := x
  obtain ⟨sy,b,hb,nb,fy,db⟩ := y
  obtain ⟨v,hv,dv,ne⟩ := short a ha b hb na nb (by linarith) (by linarith)
  have hb' : signal b v ∈ H := H.mul_mem (H.mul_mem hv hb) (H.inv_mem hv)
  exact ⟨sx.union sy,diff a (signal b v),
    H.mul_mem (H.inv_mem (H.mul_mem hb' ha)) (H.mul_mem ha hb'),
    fun e => ne (inv_mul_eq_one.mp e).symm,kill_union sx sy ha hb' fx (sy.shift hv fy),
    budget D p dv da db⟩

#print axioms paid.merge
end WeightedTree
end

