import Radius.Haar

/-! The tests, directions and centres may live in an arbitrary real Hilbert space. -/

noncomputable section
open MeasureTheory Module Real Metric
open scoped RealInnerProductSpace BigOperators
namespace Babai
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι I : Type*} [Fintype ι]


/-- Infinite ambient spaces are allowed. The proof uses only the span of
the finitely many tests, centres, and principal axes of the ellipsoids. -/
theorem logdet_frame (T : Finset E) (L : Finset I) (b : I → ι → E)
    (hb : ∀ i ∈ L, Orthonormal ℝ (b i)) (c : I → E) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {H : ℝ} (hH : 1 ≤ H)
    (hT : (T.card : ℝ) ≤ exp (3*H)) (hL : (L.card : ℝ) ≤ exp H)
    (hcover : ∀ z : E, (∀ w ∈ T, |⟪z, w⟫| ≤ 4*H * ‖w‖) →
      ∃ j ∈ L, (∑ i, a i * ⟪b j i, z - c j⟫ ^ 2) ≤ 1) :
    ∑ i, log (1+a i) ≤ 2*H+3 := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · simp only [Fintype.sum_empty]
    linarith
  obtain ⟨i0⟩ := hi
  obtain ⟨j0,hj0,_⟩ := hcover 0 (fun w _ => by
    rw [inner_zero_left, abs_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _))
  let D := (T : Set E) ∪ c '' (L : Set I) ∪ ⋃ j ∈ (L : Set I), Set.range (b j)
  have hD : D.Finite := ((T.finite_toSet).union (L.finite_toSet.image c)).union
    (L.finite_toSet.biUnion (fun j _ => Set.finite_range (b j)))
  let W := Submodule.span ℝ D
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ hD
  let p := W.orthogonalProjectionOnto
  have hx (x : E) (h : x ∈ D) : (p x : E) = x := by
    let y : W := ⟨x,Submodule.subset_span h⟩
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y)
  have hd (j : I) (hj : j ∈ L) (i : ι) : (p (b j i) : E) = b j i :=
    hx _ (Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,i,rfl⟩))
  have hc (j : I) (hj : j ∈ L) : (p (c j) : E) = c j :=
    hx _ (Or.inl (Or.inr ⟨j,hj,rfl⟩))
  have horth (j : I) (hj : j ∈ L) : Orthonormal ℝ (fun i => p (b j i)) := by
    rw [orthonormal_iff_ite]
    intro i k
    change ⟪(p (b j i) : E),(p (b j k) : E)⟫ = _
    rw [hd j hj,hd j hj]
    exact orthonormal_iff_ite.mp (hb j hj) i k
  have : Nontrivial W := ⟨p (b j0 i0), 0, (horth j0 hj0).ne_zero i0⟩
  refine logdet_orthogonal (T.image p) L (fun j i => p (b j i)) horth
    (fun j => p (c j)) a ha hH ((Nat.cast_le.mpr Finset.card_image_le).trans hT) hL ?_
  intro z hz
  have htest (w : E) (hw : w ∈ T) : |⟪(z : E),w⟫| ≤ 4 * H * ‖w‖ := by
    have hk := hz (p w) (Finset.mem_image_of_mem p hw)
    change |⟪(z : E),(p w : E)⟫| ≤ 4 * H * ‖(p w : E)‖ at hk
    rwa [hx w (Or.inl (Or.inl hw))] at hk
  obtain ⟨j,hj,hq⟩ := hcover (z : E) htest
  refine ⟨j,hj,?_⟩
  change (∑ i, a i * ⟪(p (b j i) : E),(z : E) - (p (c j) : E)⟫ ^ 2) ≤ 1
  simp_rw [hd j hj,hc j hj]
  exact hq

end Babai
