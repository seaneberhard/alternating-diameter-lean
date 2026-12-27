import OpenCore

/-!
The small excess case in the array argument of Section 5. Take τ = n^(β-1)
and use cap X τ when weight (ker X τ) is small. Clipping commutes with the
simultaneous relabelling of every coordinate, so it costs nothing in err.
The exact decomposition mass_eq also controls the lower bound for mass.
-/

noncomputable section
open Finset Real
namespace Diameter250.Faster.Independent.ClipCost
open Diameter250.Faster.Independent.Core

variable {n : ℕ} {P : Type} [Fintype P] [NeZero n] {X : Arr P n} {A τ : ℝ}

private theorem scalar (ht : 0 < τ) (x : ℝ) :
    let y := max (-√τ) (min (√τ) x)
    let e := max 0 (x^2 - τ)
    y^2 ≤ τ ∧ x^2 = y^2 + e ∧ (x-y)^2 ≤ e := by
  dsimp only
  have hp := Real.sqrt_nonneg τ
  have hs := Real.sq_sqrt ht.le
  have hpm : -√τ ≤ √τ := neg_le_self hp
  rcases le_total x (-√τ) with hl | hl
  · have he : (x - -√τ)^2 ≤ x^2 - τ := by
      linarith only [hs, mul_nonneg hp (sub_nonneg.mpr hl)]
    rw [min_eq_right (hl.trans hpm), max_eq_left hl,
      max_eq_right ((sq_nonneg _).trans he)]
    exact ⟨by rw [neg_sq, hs], by rw [neg_sq, hs]; ring, he⟩
  rcases le_total (√τ) x with hu | hu
  · have he : (x - √τ)^2 ≤ x^2 - τ := by
      linarith only [hs, mul_nonneg hp (sub_nonneg.mpr hu)]
    rw [min_eq_left hu, max_eq_right hpm, max_eq_right ((sq_nonneg _).trans he)]
    exact ⟨hs.le, by rw [hs]; ring, he⟩
  have hx : x^2 ≤ τ := by
    linarith only [hs, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  rw [min_eq_right hu, max_eq_right hl, max_eq_left (sub_nonpos.mpr hx)]
  exact ⟨hx, by ring, by simp⟩

theorem cap_sq (X : Arr P n) (ht : 0 < τ) (z : Input P n) (i : Fin n) :
    (cap X τ z i)^2 ≤ τ := (scalar ht (X z i)).1

theorem sq_eq (X : Arr P n) (ht : 0 < τ) (z : Input P n) (i : Fin n) :
    (X z i)^2 = (cap X τ z i)^2 + ker X τ z i := (scalar ht (X z i)).2.1

theorem cap_lines [DecidableEq P] (h : lines X A) (ht : 0 < τ) :
    lines (cap X τ) A := by
  have hle (z : Input P n) (i : Fin n) : (cap X τ z i)^2 ≤ (X z i)^2 :=
    (le_add_of_nonneg_right (show 0 ≤ ker X τ z i from le_max_left _ _)).trans_eq
      (sq_eq X ht z i).symm
  constructor
  · intro z
    exact (sum_le_sum (fun i _ => hle z i)).trans (h.1 z)
  intro z c i
  exact (sum_le_sum (fun a _ => hle (Function.update z c a) i)).trans (h.2 z c i)

theorem cap_dist (X : Arr P n) (ht : 0 < τ) :
    Core.dist X (cap X τ) ≤ weight (ker X τ) := by
  unfold Core.dist weight
  exact Law.ex_mono _ fun z => sum_le_sum fun i _ => (scalar ht (X z i)).2.2

private theorem clip_lipschitz (a x y : ℝ) :
    (max (-a) (min a x) - max (-a) (min a y))^2 ≤ (x-y)^2 := by
  apply sq_le_sq.mpr
  have zero : |a-a| ≤ |x-y| := by rw [sub_self, abs_zero]; exact abs_nonneg _
  have zero' : |-a - -a| ≤ |x-y| := by rw [sub_self, abs_zero]; exact abs_nonneg _
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le zero' ((abs_min_sub_min_le_max _ _ _ _).trans (max_le zero le_rfl)))

/-- In particular, the same pointwise bound holds before averaging over
either of the two word laws. -/
theorem cap_err (X : Arr P n) (τ : ℝ) (g : Babai.Alt.A n) :
    err (cap X τ) g ≤ err X g := by
  unfold err Core.dist
  refine Law.ex_mono _ fun z => sum_le_sum fun i _ => ?_
  exact clip_lipschitz (√τ) (X z i) (shift X g z i)

theorem mass_eq (X : Arr P n) (ht : 0 < τ) :
    mass X = mass (cap X τ) + weight (ker X τ) := by
  unfold mass weight
  rw [← Law.ex_add]
  refine Law.ex_congr _ fun z => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sq_eq X ht z i

theorem cap_mass (X : Arr P n) (ht : 0 < τ) :
    mass X ≤ 2 * mass (cap X τ) + 2 * weight (ker X τ) := by
  have nn : 0 ≤ mass X := Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [nn, mass_eq X ht]

/-- The projection onto the constant output direction is contractive in
counting norm. This estimate works for any perturbation of the array. -/
theorem centre_change (X Y : Arr P n) :
    centre Y ≤ 2 * centre X + 2 * Core.dist X Y := by
  unfold centre Core.dist
  rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun z => ?_
  have h := Babai.sum_sq_le (fun i => X z i - Y z i)
  rw [Fintype.card_fin, Babai.energy, sum_sub_distrib] at h
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  apply (div_le_iff₀ hn).mpr
  rw [add_mul, mul_assoc 2 (_ / _) _, div_mul_cancel₀ _ hn.ne']
  linarith only [h, sq_nonneg (2*(∑ i, X z i) - (∑ i, Y z i))]

theorem cap_centre (X : Arr P n) (ht : 0 < τ) :
    centre (cap X τ) ≤ 2 * centre X + 2 * weight (ker X τ) := by
  apply (centre_change X _).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap_dist X ht) (by norm_num))


end Diameter250.Faster.Independent.ClipCost
end
