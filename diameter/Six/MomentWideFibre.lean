import Six.MomentWideMixed
import Six.MomentFibre
import Six.MomentSplit

/-!
# Averaging the refined two-section bound

The same disintegration as in Six.MomentFibre and Six.MomentJoint now uses the
singleton price, as required at paper lines 1066–1086, 2502–2505 and 3230.
-/

noncomputable section
open Finset Babai Babai.Alt Babai.Alt.Reading
open Six.MomentSection Six.MomentPlacement Six.MomentWideArrow
open Six.MomentArrow (loops)
open Six.MomentFibre (project_fresh)
open scoped Classical
namespace Six.MomentWideFibre

variable {n k p q d : ℕ} {C : Finset (A n)} {ν : Law C}
  {u : Tuples n q → ℝ} {U D : Finset (Fin n)}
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
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (524/1000:ℝ))
    (e e' : (↥U ⊕ Fin d) ≃ Fin q)
    (S : Finset (Tuples n q × Tuples n q))
    (hS : ∀ z ∈ S, loops T (univ.image z.1 ∩ univ.image z.2) = D)
    (hl : ∀ z ∈ S, ∀ x, z.1 (e (.inl x)) = R (ι x))
    (hr : ∀ z ∈ S, ∀ x, z.2 (e' (.inl x)) = R (ι x)) :
    (∑ z ∈ S, ν.mean (fun v => bit (v • R = P) *
      (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-(4756/10000:ℝ)*d) *
        (a u U (placement e) * a u U (placement e')) := by
  let F (z : Tuples n q × Tuples n q) := (project e z.1, project e' z.2)
  let g (w : Tuples n d × Tuples n d) :=
    if ∀ x ∈ univ.image w.1 ∩ univ.image w.2, T x ≠ x then price T p w.1 w.2 else 0
  have hinj : Set.InjOn F ↑S := by
    intro z hz w hw heq
    exact Prod.ext
      (project_inj_of_fits e (ι.trans R) (hl z hz) (hl w hw) (congrArg Prod.fst heq))
      (project_inj_of_fits e' (ι.trans R) (hr z hz) (hr w hw) (congrArg Prod.snd heq))
  have hsum : (∑ z ∈ S, g (F z)) ≤ (n:ℝ)^(-(4756/10000:ℝ)*d) := by
    rw [← sum_image hinj]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (f := g) ?_).trans ?_
    · intro w _ _
      unfold g
      split
      · simp only [price,slots,loss]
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
    exact (le_abs_self _).trans (Six.MomentWideMixed.section_bound exacts big room P R hu off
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
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (524/1000:ℝ)) :
    (∑ z : Tuples n q × Tuples n q with loops T (univ.image z.1 ∩ univ.image z.2) = D,
      ν.mean (fun v => bit (v • R = P) *
        (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-(4756/10000:ℝ)*d) *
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
        ν.prob (fun v => v • R = P) * (n:ℝ)^(-(4756/10000:ℝ)*d) *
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


open Six.MomentDisintegrate Six.MomentSplit
theorem sum_joint (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+D.card+4*(q-D.card) ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (Y : Tuples n D.card)
    (hY : Apart P Y) (hX : ∀ i, R i ∉ D)
    (hD : D ⊆ loops T univ) (hq : D.card ≤ q)
    (size : Scale n (p+D.card) (q-D.card))
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (524/1000:ℝ)) :
    (∑ z : Pair n q with common T z = D,
      ν.mean (fun v => bit (v • R = P ∧ v • listed D = Y) * pairTerm u T z v)) ≤
      ν.prob (fun v => v • R = P ∧ v • listed D = Y) *
        (∑ φ : ↥(univ.image Y) ↪ Fin q, ∑ ψ : ↥(univ.image Y) ↪ Fin q,
          a u (univ.image Y) φ * a u (univ.image Y) ψ) *
        (n:ℝ)^(-(4756/10000:ℝ)* (↑(q-D.card:ℕ):ℝ)) := by
  let U := univ.image Y
  let X := listed D
  have hx : Apart R X := apart_listed hX
  let P' := Six.MomentDisintegrate.join P Y hY
  let R' := Six.MomentDisintegrate.join R X hx
  obtain ⟨c, hc, _⟩ := Six.MomentSection.placement_unique_of_image
    (U := U) (Function.Embedding.subtype _) Y (fun x => x.property)
  let ι := c.trans (Fin.natAddEmb p)
  have hP (x : ↥U) : P' (ι x) = x.val :=
    (join_right P Y hY (c x)).trans (hc x)
  have hR (x : ↥U) : R' (ι x) = X (c x) := join_right R X hx (c x)
  have rangeX (x) : x ∈ D ↔ ∃ y, R' (ι y) = x := by
    have hxD : univ.image X = D := listed_image D
    conv_lhs => rw [← hxD]
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      let y : ↥U := ⟨Y i, mem_image_of_mem Y (mem_univ i)⟩
      have hy : c y = i := Y.injective (hc y)
      exact ⟨y, (hR y).trans (congrArg X hy)⟩
    · rintro ⟨y, rfl⟩
      exact mem_image.mpr ⟨c y, mem_univ _, (hR y).symm⟩
  have hT (x) : T (R' (ι x)) = R' (ι x) :=
    (mem_filter.mp (hD ((rangeX _).mpr ⟨x, rfl⟩))).2
  have off' : ∀ y, u y ≠ 0 → ∀ i j, P' i ≠ y j ∨ P' i ∈ U := by
    intro y hy i j
    induction i using Fin.addCases with
    | left l =>
      left
      change P' (Fin.castAddEmb D.card l) ≠ y j
      rw [show P' (Fin.castAddEmb D.card l) = P l from join_left P Y hY l]
      exact off y hy l j
    | right r =>
      right
      change P' (Fin.natAddEmb p r) ∈ U
      rw [show P' (Fin.natAddEmb p r) = Y r from join_right P Y hY r]
      exact mem_image_of_mem Y (mem_univ _)
  have hd : U.card + (q-D.card) = q := by
    unfold U
    rw [image_card, Nat.add_sub_of_le hq]
  have bound := sum_fibre exacts big room P' R' hu off'
    T ι hP hT rangeX hd size hfix
  rw [joint_prob hx hY, mul_right_comm]
  refine le_trans (le_of_eq ?_) bound
  apply sum_congr rfl
  intro z _
  apply ν.congr
  intro v _
  rw [joint_eq hx hY v]
  rfl

end Six.MomentWideFibre
