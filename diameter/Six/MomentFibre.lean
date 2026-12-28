import Six.MomentMixed
import Six.MomentArrow

/-!
# Fourth moment for a prescribed image of the common fixed letters

Paper, lines 401–433. The two placements partition the tuple pairs.
Within a placement pair projection to the free coordinates is injective
and the two projected tuples share no fixed letter. This gives the product
of the two placement masses times the summed price of the free arrows.
-/

open Finset Babai Babai.Alt Babai.Alt.Reading
open Six.MomentSection Six.MomentPlacement Six.MomentArrow
open scoped Classical

noncomputable section
namespace Six.MomentFibre

variable {n k p q d : ℕ} {C : Finset (A n)} {ν : Law C}
  {u : Tuples n q → ℝ} {U D : Finset (Fin n)}

/-- Once all common fixed letters have been prescribed, none remain
among the two projected tuples. -/
theorem project_fresh (T : Equiv.Perm (Fin n)) (r : ↥U ↪ Fin n)
    (hD : ∀ x, x ∈ D ↔ ∃ y, r y = x)
    (e e' : (↥U ⊕ Fin d) ≃ Fin q) (z z' : Tuples n q)
    (h : loops T (univ.image z ∩ univ.image z') = D)
    (hz : ∀ x, z (e (.inl x)) = r x) :
    ∀ x ∈ univ.image (project e z) ∩ univ.image (project e' z'), T x ≠ x := by
  intro x hx hfix
  obtain ⟨hl, hr⟩ := mem_inter.mp hx
  obtain ⟨i, _, hi⟩ := mem_image.mp hl
  obtain ⟨j, _, hj⟩ := mem_image.mp hr
  have hxD : x ∈ D := by
    rw [← h]
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_, ?_⟩, hfix⟩
    · exact mem_image.mpr ⟨e (.inr i), mem_univ _, hi⟩
    · exact mem_image.mpr ⟨e' (.inr j), mem_univ _, hj⟩
  obtain ⟨v, hv⟩ := (hD x).mp hxD
  have he : Sum.inl v = Sum.inr i := e.injective
    (z.injective (((hz v).trans hv).trans hi.symm))
  cases he

/-- Sum over any collection of distinct pairs sharing the prescribed
placements. The prefix includes the assignment of the fixed letters. -/
theorem sum_placed (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*d ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U)
    (T : Equiv.Perm (Fin n)) (ι : ↥U ↪ Fin p)
    (hP : ∀ x, P (ι x) = x.val)
    (hT : ∀ x, T (R (ι x)) = R (ι x))
    (hD : ∀ x, x ∈ D ↔ ∃ y, R (ι y) = x)
    (size : Scale n p d)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ))
    (e e' : (↥U ⊕ Fin d) ≃ Fin q)
    (S : Finset (Tuples n q × Tuples n q))
    (hS : ∀ z ∈ S, loops T (univ.image z.1 ∩ univ.image z.2) = D)
    (hl : ∀ z ∈ S, ∀ x, z.1 (e (.inl x)) = R (ι x))
    (hr : ∀ z ∈ S, ∀ x, z.2 (e' (.inl x)) = R (ι x)) :
    (∑ z ∈ S, ν.mean (fun v => bit (v • R = P) *
      (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-(43/100:ℝ)*d) *
        (a u U (placement e) * a u U (placement e')) := by
  let F (z : Tuples n q × Tuples n q) := (project e z.1, project e' z.2)
  let g (w : Tuples n d × Tuples n d) :=
    if ∀ x ∈ univ.image w.1 ∩ univ.image w.2, T x ≠ x then price T p w.1 w.2 else 0
  have hinj : Set.InjOn F ↑S := by
    intro z hz w hw heq
    exact Prod.ext
      (project_inj_of_fits e (ι.trans R) (hl z hz) (hl w hw) (congrArg Prod.fst heq))
      (project_inj_of_fits e' (ι.trans R) (hr z hz) (hr w hw) (congrArg Prod.snd heq))
  have hsum : (∑ z ∈ S, g (F z)) ≤ (n:ℝ)^(-(43/100:ℝ)*d) := by
    rw [← sum_image hinj]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (f := g) ?_).trans ?_
    · intro w _ _
      unfold g
      split
      · simp only [price, slots]
        positivity
      · exact le_rfl
    · rw [Fintype.sum_prod_type]
      exact sum_price T size hfix
  let b := ν.prob (fun v => v • R = P)
  let c := a u U (placement e) * a u U (placement e')
  have point (z) (hz : z ∈ S) :
      ν.mean (fun v => bit (v • R = P) *
        (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2))))) ≤
      b * g (F z) * c := by
    have fresh := project_fresh T (ι.trans R) hD e e' z.1 z.2 (hS z hz) (hl z hz)
    unfold g F
    rw [ite_eq_left fresh]
    exact (le_abs_self _).trans (Six.MomentMixed.section_bound exacts big room P R hu off
      T z.1 z.2 e e' ι hP (hl z hz) (hr z hz) hT)
  refine (sum_le_sum point).trans ?_
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (ν.prob_nonneg _))
    (mul_nonneg (a_nonneg _ _ _) (a_nonneg _ _ _))

/-- The complete contribution of all pairs with the same set of common
fixed letters D, conditional on a given assignment from D onto U. -/
theorem sum_fibre (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*d ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U)
    (T : Equiv.Perm (Fin n)) (ι : ↥U ↪ Fin p)
    (hP : ∀ x, P (ι x) = x.val)
    (hT : ∀ x, T (R (ι x)) = R (ι x))
    (hD : ∀ x, x ∈ D ↔ ∃ y, R (ι y) = x)
    (hd : U.card + d = q)
    (size : Scale n p d)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ)) :
    (∑ z : Tuples n q × Tuples n q with loops T (univ.image z.1 ∩ univ.image z.2) = D,
      ν.mean (fun v => bit (v • R = P) *
        (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-(43/100:ℝ)*d) *
        (∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q, a u U φ * a u U ψ) := by
  let S := univ.filter (fun z : Tuples n q × Tuples n q =>
    loops T (univ.image z.1 ∩ univ.image z.2) = D)
  let F (z : Tuples n q × Tuples n q) := ν.mean (fun v => bit (v • R = P) *
    (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))
  have place (z : Tuples n q × Tuples n q) :
      ∃ w : (↥U ↪ Fin q) × (↥U ↪ Fin q), z ∈ S →
        (∀ x, z.1 (w.1 x) = R (ι x)) ∧ (∀ x, z.2 (w.2 x) = R (ι x)) := by
    by_cases hz : z ∈ S
    · have both (x : ↥U) : R (ι x) ∈ univ.image z.1 ∩ univ.image z.2 := by
        have hm : R (ι x) ∈ D := (hD _).mpr ⟨x, rfl⟩
        rw [← (mem_filter.mp hz).2] at hm
        exact (mem_filter.mp hm).1
      obtain ⟨φ, hφ, _⟩ := placement_unique_of_image (ι.trans R) z.1
        (fun x => (mem_inter.mp (both x)).1)
      obtain ⟨ψ, hψ, _⟩ := placement_unique_of_image (ι.trans R) z.2
        (fun x => (mem_inter.mp (both x)).2)
      exact ⟨(φ, ψ), fun _ => ⟨hφ, hψ⟩⟩
    · let φ := U.equivFin.toEmbedding.trans (Fin.castLEEmb (show U.card ≤ q by omega))
      exact ⟨(φ,φ), fun h => False.elim (hz h)⟩
  choose G hG using place
  have hmap : ∀ z ∈ S, G z ∈ univ := fun z _ => mem_univ _
  have part (w : (↥U ↪ Fin q) × (↥U ↪ Fin q)) :
      (∑ z ∈ S with G z = w, F z) ≤
        ν.prob (fun v => v • R = P) * (n:ℝ)^(-(43/100:ℝ)*d) *
          (a u U w.1 * a u U w.2) := by
    obtain ⟨e, he⟩ := frame_exists w.1 hd
    obtain ⟨e', he'⟩ := frame_exists w.2 hd
    have hφ : placement e = w.1 := Function.Embedding.ext he
    have hψ : placement e' = w.2 := Function.Embedding.ext he'
    conv_rhs => rw [← hφ, ← hψ]
    refine sum_placed exacts big room P R hu off T ι hP hT hD size hfix e e' _
      (fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).2) ?_ ?_
    · intro z hz x
      obtain ⟨hs, hzw⟩ := mem_filter.mp hz
      rw [he, ← hzw]
      exact (hG z hs).1 x
    · intro z hz x
      obtain ⟨hs, hzw⟩ := mem_filter.mp hz
      rw [he', ← hzw]
      exact (hG z hs).2 x
  change (∑ z ∈ S, F z) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap F]
  refine (sum_le_sum fun w _ => part w).trans_eq ?_
  rw [← mul_sum, Fintype.sum_prod_type]

end Six.MomentFibre
