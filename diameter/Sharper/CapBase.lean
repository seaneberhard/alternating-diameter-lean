import OpenCore

/-! Coordinatewise radial scaling and the conversion from uniform measure
on all coordinates to counting measure on the chosen output. -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.CapBase
open Core

def shrink (D t : ℝ) := if t ≤ D then 1 else D / t

theorem shrink_nonneg {D t : ℝ} (hD : 0 < D) : 0 ≤ shrink D t := by
  unfold shrink
  split
  · exact zero_le_one
  · rename_i h
    exact div_nonneg hD.le (hD.trans (lt_of_not_ge h)).le

theorem shrink_le {D t : ℝ} (hD : 0 < D) : shrink D t ≤ 1 := by
  unfold shrink
  split
  · exact le_rfl
  · rename_i h
    exact (div_le_one (hD.trans (lt_of_not_ge h))).mpr (lt_of_not_ge h).le

theorem shrink_mul {D t : ℝ} (hD : 0 < D) : shrink D t * t = min t D := by
  unfold shrink
  split
  · rename_i h
    rw [one_mul, min_eq_left h]
  · rename_i h
    rw [min_eq_right (lt_of_not_ge h).le, div_mul_cancel₀ _ (hD.trans (lt_of_not_ge h)).ne']

variable {P : Type} [DecidableEq P] {n : ℕ} [NeZero n]

def line (J : Input P n → ℝ) (d : P) (z : Input P n) : ℝ :=
  (unif (Fin n)).ex fun x => J (Function.update z d x)

def clip (D : ℝ) (J : Input P n → ℝ) (d : P) (z : Input P n) : ℝ :=
  shrink D (line J d z) * J z

def output (c : P) (J : Input P n → ℝ) : Arr (Rest c) n :=
  fun z i => Real.sqrt (J (fill c i z) / n)

theorem line_update (J : Input P n → ℝ) (d : P) (z : Input P n) (x : Fin n) :
    line J d (Function.update z d x) = line J d z := by
  simp only [line, Function.update_idem]

theorem clip_line (D : ℝ) (J : Input P n → ℝ) (d : P) (z : Input P n) :
    line (clip D J d) d z = shrink D (line J d z) * line J d z := by
  change (unif (Fin n)).ex (fun x => shrink D (line J d (Function.update z d x)) *
    J (Function.update z d x)) = _
  simp only [line_update, Law.ex_const_mul]
  rfl

end Diameter250.Faster.Independent.CapBase
end
