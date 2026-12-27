import BallRows
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Section 4, from centred Euclidean rows to the coupled directions.

At a fixed nonzero row z take J to be the joint law of (D,v,b,b') and
m the law of bv. The letter actions of bv and b'v agree on the prefix,
so their relative permutation restricts to its complement. Both directions
are pulled back from the same target row along the two letter actions.
The counting norm agrees with the angular convention in RowGap because
the coordinate vectors are normalized before the inner product is taken.
-/

noncomputable section
open Finset Babai.Alt
open scoped InnerProductSpace

namespace Diameter250.Faster.Independent.IdentifyRow

open Exceptional RowGap

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n p : ℕ}

/-- Push a row vector forward along the permutation of letters. -/
def rot (g : A n) : E n →ₗᵢ[ℝ] E n :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ g.val).toLinearIsometry

@[simp] theorem rot_apply (g : A n) (f : E n) (i : Fin n) :
    rot g f i = f (g.val.symm i) := rfl

/-- The simultaneous action on the ordered prefix. -/
def act (g : A n) : Equiv.Perm (Tuples n p) := MulAction.toPerm g

@[simp] theorem act_apply (g : A n) (z : Tuples n p) : act g z = g • z := rfl

theorem act_letter (g : A n) (z : Tuples n p) (i : Fin p) :
    act g z i = g.val (z i) := rfl

private lemma complement_sum (P : Finset (Fin n)) (f : Fin n → ℝ)
    (hf : ∀ i ∈ P, f i = 0) :
    (∑ i : ↥(Pᶜ), f i.val) = ∑ i, f i := by
  rw [← sum_subtype (p := fun i => i ∈ Pᶜ) Pᶜ (fun _ => Iff.rfl) f]
  exact sum_subset (subset_univ _) fun i _ hi => hf i (by simpa using hi)

private lemma direction_apply (f : E n) (i : Fin n) :
    direction f i = ‖f‖⁻¹ * f i := rfl

private lemma direction_unit (f : E n) (hf : f ≠ 0) :
    ‖direction f‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg f)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]

private lemma source (P : Finset (Fin n)) (f : E n)
    (hP : ∀ i ∈ P, f i = 0) (hz : ∑ i, f i = 0) (hf : f ≠ 0) :
    (∑ i : ↥(Pᶜ), (direction f i.val)^2) = 1 ∧
    (∑ i : ↥(Pᶜ), direction f i.val) = 0 := by
  have hp (i : Fin n) (hi : i ∈ P) : direction f i = 0 := by
    rw [direction_apply, hP i hi, mul_zero]
  constructor
  · rw [complement_sum P (fun i => (direction f i)^2) (fun i hi => by simp [hp i hi]),
      ← EuclideanSpace.real_norm_sq_eq, direction_unit f hf, one_pow]
  · rw [complement_sum P (fun i => direction f i) hp]
    simp only [direction_apply, ← mul_sum, hz, mul_zero]

/-- Even the zero target row is admissible. No calculation divides by its norm. -/
private lemma target (P : Finset (Fin n)) (g : A n) (f : E n) :
    (∑ i : ↥(Pᶜ), (direction f (g.val i.val))^2) ≤ 1 := by
  rw [← sum_subtype (p := fun i => i ∈ Pᶜ) Pᶜ (fun _ => Iff.rfl)
    (fun i => (direction f (g.val i))^2)]
  calc
    _ ≤ ∑ i, (direction f (g.val i))^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ i, (direction f i)^2 := Equiv.sum_comp g.val (fun i => (direction f i)^2)
    _ = ‖direction f‖^2 := (EuclideanSpace.real_norm_sq_eq _).symm
    _ ≤ 1 := by
      simpa only [one_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (direction_norm_le f) 2

private lemma inner_rot (P : Finset (Fin n)) (g : A n) (a b : E n)
    (ha : ∀ i ∈ P, a i = 0) :
    (∑ i : ↥(Pᶜ), a i.val * b (g.val i.val)) = ⟪rot g a, b⟫_ℝ := by
  rw [complement_sum P (fun i => a i * b (g.val i))
    (fun i hi => by rw [ha i hi, zero_mul]), PiLp.inner_apply]
  refine Fintype.sum_equiv g.val _ _ fun i => ?_
  rw [rot_apply, g.val.symm_apply_apply, Real.inner_apply]

/-- If a and b agree on P, then b⁻¹a induces a permutation of the complement. -/
theorem relative (P : Finset (Fin n)) (a b : A n)
    (h : ∀ i ∈ P, a.val i = b.val i) :
    ∃ q : Equiv.Perm ↥(Pᶜ), ∀ i, a.val i.val = b.val (q i).val := by
  let r : Equiv.Perm (Fin n) := a.val.trans b.val.symm
  have fix (i : Fin n) (hi : i ∈ P) : r i = i := by
    change b.val.symm (a.val i) = i
    rw [h i hi, b.val.symm_apply_apply]
  have pres (i : Fin n) : r i ∈ Pᶜ ↔ i ∈ Pᶜ := by
    simp only [mem_compl]
    apply not_congr
    constructor
    · intro hi
      rwa [r.injective (fix (r i) hi)] at hi
    · intro hi
      rwa [fix i hi]
  refine ⟨r.subtypePerm (p := fun i => i ∈ Pᶜ) pres, fun i => ?_⟩
  exact (b.val.apply_symm_apply (a.val i.val)).symm

/-- A nonzero centred row supplies all the coordinates required by BallRows. -/
theorem identify {T : Kernel n} {x : Tuples n p → E n} {z : Tuples n p}
    (off : ∀ z i, i ∈ underlying z → x z i = 0)
    (centered : ∀ z, ∑ i, x z i = 0) (nz : x z ≠ 0)
    (J : Law (Finset (Fin n) × A n × A n × A n)) (m W : Law (A n))
    (left : J.map (fun o => o.2.2.1 * o.2.1) = m)
    (right : J.map (fun o => o.2.2.2 * o.2.1) = m)
    (same : ∀ o ∈ J.support, ∀ i ∈ underlying z,
      (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i)
    (kernel : ∀ i j : Fin n, T (underlying z) i j =
      J.pr (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j))
    (dom : ∀ h, m.mass h ≤ 4 * W.mass h) :
    BallRows.CoupledRow T (underlying z) W (RowGap.angular W.mass act rot x z) := by
  classical
  let P := underlying z
  let L := fun o : Finset (Fin n) × A n × A n × A n => o.2.2.1 * o.2.1
  let R := fun o : Finset (Fin n) × A n × A n × A n => o.2.2.2 * o.2.1
  have perm : ∀ o, ∃ q : Equiv.Perm ↥(Pᶜ), o ∈ J.support →
      ∀ i, (L o).val i.val = (R o).val (q i).val := by
    intro o
    by_cases ho : o ∈ J.support
    · obtain ⟨q,hq⟩ := relative P (L o) (R o) (same o ho)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨Equiv.refl _, fun h => (ho h).elim⟩
  choose σ hσ using perm
  have src := source P (x z) (off z) (centered z) nz
  refine ⟨J,m,(fun i => direction (x z) i.val),
    (fun g i => direction (x (act g z)) (g.val i.val)), σ, src.1, src.2,
    (fun g => target P g (x (act g z))), left, right, ?_, ?_, dom, ?_⟩
  · intro o ho i
    have he : act (L o) z = act (R o) z := by
      refine Function.Embedding.ext fun k => ?_
      exact same o ho (z k) (mem_map.mpr ⟨k, mem_univ _, rfl⟩)
    change direction (x (act (L o) z)) ((L o).val i.val) =
      direction (x (act (R o) z)) ((R o).val (σ o i).val)
    rw [he, hσ o ho i]
  · intro i j _
    rw [kernel]
    refine J.pr_congr_support fun o ho => ?_
    change (L o).val i.val = (R o).val j.val ↔ σ o i = j
    rw [hσ o ho i]
    exact ⟨fun h => Subtype.ext ((R o).val.injective h), fun h => by rw [h]⟩
  · rw [Law.ex_eq_sum_mass, RowGap.angular]
    refine sum_congr rfl fun g _ => ?_
    refine congrArg (fun c : ℝ => W.mass g * (1 - c)) ?_
    exact inner_rot P g (direction (x z)) (direction (x (act g z)))
      (fun i hi => by rw [direction_apply, off z i hi, mul_zero])


end Diameter250.Faster.Independent.IdentifyRow
end
