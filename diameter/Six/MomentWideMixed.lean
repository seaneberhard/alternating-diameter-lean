import Six.MomentSection
import Six.MomentRefine
import Six.MomentWideArrow
import Reduction.ReadArrowPair

/-!
# The two sections in the signed fourth moment

Paper, lines 1066–1086, 2502 and 3230. This adapts the numbering of arrow endpoints from
Reduction.ReadArrowSigned and the conditional averaging of
Reduction.ReadArrowPair. Different placements give different functions,
and the bound must retain the product of their squared norms.
-/

noncomputable section
open Finset Babai Babai.Alt Babai.Alt.Reading Babai.Alt.Reading.Arrow
open Six.MomentWideArrow (blocked loss)
namespace Six.MomentWideMixed

variable {n k p q : ℕ} {C : Finset (A n)} {ν : Law C}
  {P : Tuples n p} {u w : Tuples n q → ℝ}

/-- Factor the four evaluations through the tuple of distinct arrow
endpoints. The signed sum pays once per possible singleton among
the number of endpoints, even if some of the four tuples coincide. -/
theorem signed (T : Equiv.Perm (Fin n)) (z z' : Tuples n q)
    (hu : Harmonic u) (hw : Harmonic w) (off : Avoids P u) (offw : Avoids P w) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    ∃ (X : Tuples n m) (f : Tuples n m → ℝ),
      |∑ x, f x| ≤ (loss T z z') * (energy u * energy w) ∧ Avoids P f ∧
      ∀ v : A n, f (v • X) =
        u (v • z) * u (v • (T • z)) * (w (v • z') * w (v • (T • z'))) := by
  let U := arrowLabels T z ∪ arrowLabels T z'
  let Z (j : Bool × Bool) : Tuples n q :=
    if j.1 then (if j.2 then z else T • z) else (if j.2 then z' else T • z')
  have mem (j : Bool × Bool) (k : Fin q) : Z j k ∈ U := by
    rcases j with ⟨a,b⟩
    cases a <;> cases b
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
  have all (x : Fin n) (hx : x ∈ U) : ∃ j k, Z j k = x := by
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨k,_,hk⟩ := mem_image.mp h
        exact ⟨(true,true),k,hk⟩
      obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(true,false),k,hk⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(false,true),k,hk⟩
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact ⟨(false,false),k,hk⟩
  let e := U.equivFin.symm
  let X : Tuples n U.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let E (j : Bool × Bool) : Tuples U.card q :=
    ⟨fun k => e.symm ⟨Z j k,mem j k⟩,
      fun _ _ h => (Z j).injective (congrArg Subtype.val (e.symm.injective h))⟩
  have base (j : Bool × Bool) (k : Fin q) : X (E j k) = Z j k :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z j k,mem j k⟩)
  let a := fun j k => E j k
  have cov : Incidence.covers a := by
    intro i
    obtain ⟨j,k,hk⟩ := all (X i) (e i).property
    exact ⟨j,(Incidence.mem_letters _ _ _).mpr ⟨k,X.injective ((base j k).trans hk)⟩⟩
  let W (j : Bool × Bool) := if j.1 then u else w
  have harm (j) : Harmonic (W j) := by unfold W; split <;> assumption
  have avoid (j) : Avoids P (W j) := by unfold W; split <;> assumption
  let f (x : Tuples n U.card) := ∏ j, W j (face (E j) x)
  refine ⟨X,f,?_,?_,?_⟩
  · have eq (x : Tuples n U.card) : f x = ∏ j, padded (W j) (x ∘ a j) := by
      unfold f
      apply prod_congr rfl
      intro j _
      exact (padded_at (W j) (face (E j) x)).symm
    simp_rw [eq]
    let G := blocked T z z'
    have sub : G ⊆ U := by
      intro x hx
      rcases mem_union.mp (mem_inter.mp hx).1 with l|r
      · exact mem_union_left _ (mem_union_left _ l)
      · exact mem_union_right _ (mem_union_left _ r)
    let good : ↥G ↪ Fin U.card := (⟨
      (fun t : ↥G => (⟨t.val,sub t.property⟩ : ↥U)),
      (fun _ _ h => Subtype.ext (congrArg (fun t : ↥U => t.val) h))⟩ : ↥G ↪ ↥U).trans e.symm.toEmbedding
    have gx (t : ↥G) : X (good t) = t.val :=
      congrArg Subtype.val (e.apply_symm_apply ⟨t.val,sub t.property⟩)
    have covered (t : ↥G) : MomentRefine.Double a (good t) := by
      obtain ⟨src,tgt⟩ := mem_inter.mp t.property
      have left : ∃ b, t.val ∈ univ.image (Z (b,true)) := by
        rcases mem_union.mp src with l|r
        · exact ⟨true,l⟩
        · exact ⟨false,r⟩
      have right : ∃ b, t.val ∈ univ.image (Z (b,false)) := by
        rcases mem_union.mp tgt with l|r
        · exact ⟨true,l⟩
        · exact ⟨false,r⟩
      obtain ⟨b,hb⟩ := left
      obtain ⟨c,hc⟩ := right
      have atT (j) (hj : t.val ∈ univ.image (Z j)) : good t ∈ Incidence.letters a j := by
        obtain ⟨i,_,hi⟩ := mem_image.mp hj
        exact (Incidence.mem_letters _ _ _).mpr
          ⟨i,X.injective ((base j i).trans (hi.trans (gx t).symm))⟩
      exact ⟨(b,true),(c,false),by simp,atT _ hb,atT _ hc⟩
    have size : (Fintype.card (Fin U.card) : ℝ) ≤ 4*(q:ℝ)+1 := by
      rw [Fintype.card_fin]
      have le : (U.card:ℝ) ≤ 4*q := by exact_mod_cast (arrow_pair_card T z z').2
      linarith only [le]
    have bound := MomentRefine.signed a W harm cov good covered (by simp) size
    rw [Fintype.card_coe] at bound
    rw [Fintype.prod_prod_type] at bound
    simp only [Fintype.card_fin, Fintype.prod_bool, W, Bool.false_eq_true,
      ite_false, ite_true, Real.mul_self_sqrt (energy_nonneg _)] at bound
    exact bound
  · intro x hx i l
    obtain ⟨j,hj⟩ := cov l
    obtain ⟨k,hk⟩ := (Incidence.mem_letters _ _ _).mp hj
    have nz : W j (face (E j) x) ≠ 0 := by
      intro bad
      exact hx (prod_eq_zero (mem_univ j) bad)
    rw [← hk]
    exact avoid j _ nz i k
  · intro v
    have move (j : Bool × Bool) : face (E j) (v • X) = v • Z j :=
      congrArg (fun y : Tuples n q => v • y)
        (show face (E j) X = Z j from Function.Embedding.ext (base j))
    unfold f W
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,move]
    rfl

/-- Lemma 10.2, multiplied by the probability of the prescribed prefix. -/
theorem factorial_bound (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u) (hw : Harmonic w) (off : Avoids P u) (offw : Avoids P w)
    (T : Equiv.Perm (Fin n)) (z z' : Tuples n q) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    |ν.mean (fun v => bit (v • R = P) *
      (u (v • z) * u (v • (T • z)) * (w (v • z') * w (v • (T • z')))))| ≤
      ν.prob (fun v => v • R = P) * ((loss T z z') / slots (n-p) m) * (energy u * energy w) := by
  obtain ⟨X,f,small,avoids,act⟩ := Six.MomentWideMixed.signed T z z' hu hw off offw
  have fit := (Nat.add_le_add_left (arrow_pair_card T z z').2 p).trans room
  have bound := uniform exacts big P R X f avoids fit
  simp_rw [act] at bound
  intro m
  rw [mul_assoc (ν.prob _), ← mul_div_right_comm]
  exact bound.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right small (by unfold slots; positivity)) (ν.prob_nonneg _))

open Six.MomentSection Six.MomentPlacement

variable {d : ℕ} {U : Finset (Fin n)}

/-- Restriction avoids the entire enlarged prefix, including the assigned U-letters. -/
theorem avoids_prefix (e : (↥U ⊕ Fin d) ≃ Fin q)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U) : Avoids P (restrict e u) := by
  intro w hw i j eq
  have hu : P i ∈ U := by
    obtain ⟨y, hy, rfl, hn⟩ := restrict_support e u w hw
    exact (off y hn i (e (.inr j))).resolve_left (fun h => h eq)
  exact avoids_restrict e u ∅ (fun _ _ _ => notMem_empty _) w hw j
    (mem_union_right _ (eq ▸ hu))

/-- A single enlarged prefix prescription fixes the image of each common
fixed letter, with possibly different placements in the two tuples.
The factorial now involves only labels in the free coordinates. -/
theorem section_bound (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*d ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U)
    (T : Equiv.Perm (Fin n)) (z z' : Tuples n q)
    (e e' : (↥U ⊕ Fin d) ≃ Fin q) (ι : ↥U ↪ Fin p)
    (hP : ∀ x, P (ι x) = x.val)
    (hR : ∀ x, z (e (.inl x)) = R (ι x))
    (hR' : ∀ x, z' (e' (.inl x)) = R (ι x))
    (hT : ∀ x, T (R (ι x)) = R (ι x)) :
    let m := (arrowLabels T (project e z) ∪ arrowLabels T (project e' z')).card
    |ν.mean (fun v => bit (v • R = P) *
      (u (v • z) * u (v • (T • z)) * (u (v • z') * u (v • (T • z')))))| ≤
      ν.prob (fun v => v • R = P) * ((loss T (project e z) (project e' z')) / slots (n-p) m) *
        (a u U (placement e) * a u U (placement e')) := by
  have bd := Six.MomentWideMixed.factorial_bound exacts big room P R
    (harmonic_restrict e u hu) (harmonic_restrict e' u hu)
    (avoids_prefix e off) (avoids_prefix e' off) T (project e z) (project e' z')
  have eng (t : (↥U ⊕ Fin d) ≃ Fin q) :
      energy (restrict t u) = a u U (placement t) := energy_restrict t u
  rw [eng, eng] at bd
  intro m
  refine le_trans (le_of_eq (congrArg abs ?_)) bd
  apply ν.congr
  intro v _
  by_cases hv : v • R = P
  · have eval (t : (↥U ⊕ Fin d) ≃ Fin q) (y : Tuples n q)
        (hy : ∀ x, y (t (.inl x)) = R (ι x)) :
        u (v • y) = restrict t u (v • project t y) := by
      refine (restrict_eval t u (v • y) ?_).symm
      intro x
      change v.val (y (t (.inl x))) = x.val
      rw [hy]
      exact (DFunLike.congr_fun hv (ι x)).trans (hP x)
    have move (t : (↥U ⊕ Fin d) ≃ Fin q) (y : Tuples n q)
        (hy : ∀ x, y (t (.inl x)) = R (ι x)) :
        ∀ x, (T • y) (t (.inl x)) = R (ι x) := by
      intro x
      change T (y (t (.inl x))) = R (ι x)
      rw [hy, hT]
    rw [eval e z hR, eval e' z' hR', eval e _ (move e z hR), eval e' _ (move e' z' hR')]
    rfl
  · rw [bit_no hv, zero_mul, zero_mul]

end Six.MomentWideMixed
end
