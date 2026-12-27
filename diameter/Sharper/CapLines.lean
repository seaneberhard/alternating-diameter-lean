import CapBase
import JoinedLines

namespace Diameter250.Faster.Independent.CapLines
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.CapBase

private lemma fill_rest_update {P : Type} [DecidableEq P] {n : ℕ}
    (c : P) (d : Rest c) (z : Input (Rest c) n) (i x : Fin n) :
    fill c i (Function.update z d x) = Function.update (fill c i z) d.val x := by
  funext j
  by_cases hj : j = c
  · subst j
    simp [fill, Ne.symm d.property]
  have he : (⟨j,hj⟩ : Rest c) = d ↔ j = d.val := Subtype.ext_iff
  simp [fill, Function.update_apply, hj, he]

/-- Choosing c as the output turns the uniform mean on each coordinate line
of J into the sum of squares on the corresponding line of the array. -/
theorem lines_output {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    {D : ℝ} (c : P) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z)
    (h : ∀ (d : P) z, line J d z ≤ D) : lines (output c J) D := by
  have sq_output (z : Input (Rest c) n) (i : Fin n) :
      output c J z i ^ 2 = J (fill c i z) / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (hJ _) (Nat.cast_nonneg _))
  simp only [lines, sq_output]
  constructor
  · intro z
    simpa only [line, ex_unif, Fintype.card_fin, Finset.sum_div,
      ← JoinedLines.fill_update] using h c (fill c 0 z)
  · intro z d i
    simpa only [line, ex_unif, Fintype.card_fin, Finset.sum_div,
      fill_rest_update] using h d.val (fill c i z)

end Diameter250.Faster.Independent.CapLines
