import Six.MomentFibre
import Six.MomentSplit

/-!
# A prescribed ordered image of the common fixed set

Paper, lines 401–407 and 423–433. Extend the prefix by an ordering of the
set D and its ordered image Y. The sum over the two placements then has
exactly the form needed for the uniform average over the image set.
-/

open Finset Babai Babai.Alt
open Six.MomentPlacement Six.MomentArrow Six.MomentDisintegrate Six.MomentSplit
open scoped Classical

noncomputable section
namespace Six.MomentJoint

variable {n k p q : ℕ} {C : Finset (A n)} {ν : Law C}
  {u : Tuples n q → ℝ} {D : Finset (Fin n)}

theorem sum_joint (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+D.card+4*(q-D.card) ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (Y : Tuples n D.card)
    (hY : Apart P Y) (hX : ∀ i, R i ∉ D)
    (hD : D ⊆ loops T univ) (hq : D.card ≤ q)
    (size : Scale n (p+D.card) (q-D.card))
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ)) :
    (∑ z : Pair n q with common T z = D,
      ν.mean (fun v => bit (v • R = P ∧ v • listed D = Y) * pairTerm u T z v)) ≤
      ν.prob (fun v => v • R = P ∧ v • listed D = Y) *
        (∑ φ : ↥(univ.image Y) ↪ Fin q, ∑ ψ : ↥(univ.image Y) ↪ Fin q,
          a u (univ.image Y) φ * a u (univ.image Y) ψ) *
        (n:ℝ)^(-(43/100:ℝ)* (↑(q-D.card:ℕ):ℝ)) := by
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
  have bound := Six.MomentFibre.sum_fibre exacts big room P' R' hu off'
    T ι hP hT rangeX hd size hfix
  rw [joint_prob hx hY, mul_right_comm]
  refine le_trans (le_of_eq ?_) bound
  apply sum_congr rfl
  intro z _
  apply ν.congr
  intro v _
  rw [joint_eq hx hY v]
  rfl

end Six.MomentJoint
