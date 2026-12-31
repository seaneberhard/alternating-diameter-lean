import Ten.HalfSupport

/-!
# Reaching each left coset with bounded displacement

A label is constant on each coset and separates distinct cosets.
There is no symmetry requirement on the marking.
-/
open Finset Ten.Law
open scoped Classical
noncomputable section
namespace SeePrime
variable {G T : Type*} [Group G] {U : Set G} {D : Gauge G} {R : ℝ}
    {C J : Subgroup G} {f : G → T} {B : Finset T} {g : G}

theorem station (s : ℕ → Finset T) (mono : ∀ i, s i ⊆ s (i+1))
    (pos : (s 0).Nonempty) (small : ∀ i, s i ⊆ B) :
    ∃ i < B.card, s (i+1) ⊆ s i := by
  by_contra! grow
  have high (i : ℕ) (hi : i ≤ B.card) : i < (s i).card := by
    induction i with
    | zero => exact card_pos.mpr pos
    | succ i ih =>
      exact (Nat.succ_le_of_lt (ih (Nat.le_of_succ_le hi))).trans_lt
        (card_lt_card ⟨mono i,grow i hi⟩)
  exact (high _ le_rfl).not_ge (card_le_card (small _))

structure Labels (J C : Subgroup G) (f : G → T) (B : Finset T) : Prop where
  sub : C ≤ J
  hit : ∀ x ∈ J, f x ∈ B
  coset : ∀ x ∈ J, ∀ y ∈ J, f x = f y ↔ y⁻¹*x ∈ C

def Representatives (J C : Subgroup G) (D : Gauge G) (r : ℝ) :=
  ∀ x ∈ J, ∃ w ∈ J, D.dist w ≤ r ∧ w⁻¹*x ∈ C

theorem Labels.reach (s : Labels (Subgroup.closure U) C f B)
    (pr : 0 ≤ R) (cost : ∀ u ∈ U, D.dist u ≤ R) :
    Representatives (Subgroup.closure U) C D (B.card*R) := by
  let J := Subgroup.closure U
  let A := fun i : ℕ => B.filter (fun y => ∃ w ∈ J, D.dist w ≤ i*R ∧ f w = y)
  have mono (i : ℕ) : A i ⊆ A (i+1) := by
    intro y hy
    obtain ⟨h,w,hw,b,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h,w,hw,b.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ i)) pr),e⟩
  have zero : f 1 ∈ A 0 := mem_filter.mpr ⟨s.hit _ J.one_mem,1,J.one_mem,by simp [D.unit],rfl⟩
  obtain ⟨i,hi,stop⟩ := station A mono ⟨_,zero⟩ (fun _ => filter_subset _ _)
  have step (u : G) (hu : u ∈ J) (b : D.dist u ≤ R)
      (x : G) (hx : x ∈ J) (h : f x ∈ A i) : f (u*x) ∈ A i := by
    obtain ⟨_,w,hw,p,e⟩ := mem_filter.mp h
    apply stop
    refine mem_filter.mpr ⟨s.hit _ (J.mul_mem hu hx),u*w,J.mul_mem hu hw,?_,?_⟩
    · apply (D.triangle _ _).trans
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact add_le_add p b
    apply (s.coset _ (J.mul_mem hu hw) _ (J.mul_mem hu hx)).mpr
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using (s.coset _ hw _ hx).mp e
  intro x hx
  have contain : f x ∈ A i := by
    induction hx using Subgroup.closure_induction_left with
    | one => exact mem_filter.mpr ⟨s.hit _ J.one_mem,1,J.one_mem,
        by rw [D.unit]; positivity,rfl⟩
    | mul_left u hu x hx ih => exact step _ (Subgroup.subset_closure hu) (cost u hu) x hx ih
    | inv_mul_cancel u hu x hx ih =>
      exact step _ (J.inv_mem (Subgroup.subset_closure hu)) (by rw [D.rev]; exact cost u hu) x hx ih
  obtain ⟨_,w,hw,h,e⟩ := mem_filter.mp contain
  exact ⟨w,hw,h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) pr),
    (s.coset _ hx _ hw).mp e.symm⟩

#print axioms Labels.reach
end SeePrime
end
