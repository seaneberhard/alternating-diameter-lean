import Ten.InvolutionTrace

/-!
# Uniform coset bounds through convolutions

A set lies in a coset of an elementary abelian 2-subgroup precisely when
all its pairwise quotients have square one. This gives a direct proof
that arbitrary random translations and inversions preserve the coset
upper bound, with no restriction on the other independent factors.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Involution
variable {G : Type*} [Group G]

def Clique (S : Finset G) := ∀ u ∈ S, ∀ v ∈ S, Good u v

theorem cover (T : Finset G) (ht : Clique T) (x : G) (hx : x ∈ T) :
    ∃ H : Finset G, Cube H ∧ ∀ y ∈ T, x⁻¹*y ∈ H := by
  have aux (S : Finset G) (sub : S ⊆ T) :
      ∃ H : Finset G, Cube H ∧ (∀ y ∈ S, x⁻¹*y ∈ H) ∧
        ∀ z ∈ T, ∀ a ∈ H, Commute (x⁻¹*z) a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨{1},start,by simp,by simp⟩
    | @insert y S _ ih =>
      obtain ⟨hy,s⟩ := insert_subset_iff.mp sub
      obtain ⟨H,g,inside,c⟩ := ih s
      refine ⟨grow H (x⁻¹*y),g.enlarge (ht x hx y hy) (c y hy),?_,?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl|h
        · exact mem_union.mpr (.inr (mem_image.mpr ⟨1,g.one,mul_one _⟩))
        · exact mem_union.mpr (.inl (inside z h))
      intro z hz
      exact grow_central (c z hz) (compatible (ht x hx z hz) (ht x hx y hy) (ht z hz y hy))
  obtain ⟨H,g,inside,_⟩ := aux T (Subset.refl T)
  exact ⟨H,g,inside⟩

lemma clique_coset (x : G) (H : Subgroup G) (h : ∀ a ∈ H, a ^ 2 = 1)
    {u v : G} (hu : x⁻¹*u ∈ H) (hv : x⁻¹*v ∈ H) : Good u v := by
  apply good_square.mpr
  apply h
  rw [show u⁻¹*v = (x⁻¹*u)⁻¹ * (x⁻¹*v) by group]
  exact H.mul_mem (H.inv_mem hu) hv

lemma unshift (a b u v : G) (h : Good (a*u*b) (a*v*b)) : Good u v := by
  unfold Good at *
  calc
    _ = b * ((a*u*b)⁻¹ * (a*v*b))⁻¹ * b⁻¹ := by group
    _ = _ := by rw [h]; group

lemma reverse (u v : G) (h : Good u⁻¹ v⁻¹) : Good u v := by
  unfold Good at h ⊢
  calc
    _ = u⁻¹ * ((u⁻¹)⁻¹ * v⁻¹) * u := by group
    _ = u⁻¹ * ((u⁻¹)⁻¹ * v⁻¹)⁻¹ * u := congrArg (fun z => u⁻¹*z*u) h.symm
    _ = _ := by group

variable [Fintype G] {w : G → ℝ} {A : ℝ}

theorem clique_mass (hw : ∀ u, 0 ≤ w u) (ha : 0 ≤ A)
    (cap : cosetBound w A) (S : Finset G) (c : Clique S) : mass w S ≤ A := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simpa [mass] using ha
  obtain ⟨H,elem,all⟩ := cover S c x hx
  apply le_trans _ (restrict_cap w hw cap S x H elem)
  apply mono_mass _ hw
  exact fun y hy => mem_filter.mpr ⟨hy,all _ hy⟩

theorem transport {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (f : I → G → G) (reflect : ∀ i u v, Good (f i u) (f i v) → Good u v)
    (hw : ∀ u, 0 ≤ w u) (ha : 0 ≤ A) (cap : cosetBound w A)
    {q : G → ℝ}
    (law : ∀ g : G → ℝ, ∑ u, q u * g u = ∑ i, p i * ∑ v, w v * g (f i v)) :
    cosetBound q A := by
  intro x H h _
  let g (z : G) : ℝ := if x⁻¹*z ∈ H then 1 else 0
  have e : (∑ y : G with x⁻¹*y ∈ H, q y) = ∑ u, q u * g u := by
    simp [g,sum_filter]
  rw [e,law]
  calc
    _ ≤ ∑ i, p i * A := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp i)
      let S := univ.filter fun v => x⁻¹*(f i v) ∈ H
      have cl : Clique S := by
        intro u hu v hv
        exact reflect i u v (clique_coset x H h (mem_filter.mp hu).2 (mem_filter.mp hv).2)
      simpa [mass,S,g,sum_filter] using clique_mass hw ha cap S cl
    _ = _ := by rw [← sum_mul,total,one_mul]

theorem sandwiched {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (a b : I → G) (inv : I → Bool)
    (hw : ∀ u, 0 ≤ w u) (ha : 0 ≤ A) (cap : cosetBound w A)
    {q : G → ℝ} (law : ∀ g : G → ℝ, ∑ u, q u * g u =
      ∑ i, p i * ∑ v, w v * g (a i * (if inv i then v⁻¹ else v) * b i)) :
    cosetBound q A := by
  apply transport p hp total (fun i v => a i * (if inv i then v⁻¹ else v) * b i)
    _ hw ha cap law
  intro i u v h
  have z := unshift _ _ _ _ h
  split at z
  · exact reverse u v z
  · exact z

end Ten.Involution
end
#print axioms Ten.Involution.clique_mass
#print axioms Ten.Involution.sandwiched
