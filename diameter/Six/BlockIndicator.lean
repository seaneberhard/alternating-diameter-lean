import Six.BlockSpectrum
import Improved.Filter
import GroupDiameter.TwistedTraces

/-!
The square of a uniform place permutation detects every irreducible
summand once. This is the input to the tensor calculation in paper.tex,
lines 1638–1642, 1680–1687 and 2768–2778.
-/

noncomputable section
namespace Six.BlockIndicator

open Equiv Equiv.Perm Finset UnitaryRep Matrix GroupDiameter Diameter250.Parts
open scoped ComplexOrder

variable {h : ℕ}

theorem young_real (g : Perm (Fin h)) (i j : StandardTableau h) :
    star (young h g i j) = young h g i j := by
  induction g using Perm.adjacent_induction generalizing i j with
  | one => simp [Matrix.one_apply]
  | adjacent i j h =>
    rw [young_swap h]
    simp only [Young.swapMatrix, of_apply]
    split_ifs <;> simp [Young.stay, Young.move]
  | mul g h hg hh =>
    rw [_root_.map_mul, Matrix.mul_apply, star_sum]
    exact sum_congr rfl fun i _ => by rw [star_mul, hg, hh, mul_comm]

theorem square_sum {G X : Type} [Fintype G] [Group G] [Fintype X] [DecidableEq X]
    (φ : UnitaryRep G X) (irr : φ.IsIrreducible)
    (real : ∀ g i j, star (φ g i j) = φ g i j) :
    ∑ g, φ.character (g^2) = (Fintype.card G : ℂ) := by
  have row (i j : X) :
      ∑ g, φ g i j * φ g j i =
        if j = i then (Fintype.card G / Fintype.card X : ℂ) else 0 := by
    simpa only [real, eq_comm (a := i), and_self] using irr.orthogonality i j j i
  have hc : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr irr.card_pos.ne'
  simp only [character, pow_two, _root_.map_mul, Matrix.trace, diag_apply, Matrix.mul_apply]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset X)), row]
  simp [mul_div_cancel₀ _ hc]

theorem square_ex {X : Type} [Fintype X] [DecidableEq X]
    (φ : UnitaryRep (Perm (Fin h)) X) (irr : φ.IsIrreducible)
    (real : ∀ g i j, star (φ g i j) = φ g i j) :
    ((unif (Perm (Fin h))).ex fun g => (φ.character (g^2)).re) = 1 := by
  rw [ex_unif, ← Complex.re_sum, square_sum φ irr real, Complex.natCast_re]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

abbrev family (h : ℕ) := fun Y : ↥(YoungDiagram.ofCard h) => specht h Y.val

theorem indicator {X : Type} [Fintype X] [DecidableEq X]
    (V : UnitaryRep (Perm (Fin h)) X) :
    ((unif (Perm (Fin h))).ex fun g => (V.character (g^2)).re) = count (family h) V := by
  have e (Y : ↥(YoungDiagram.ofCard h)) :=
    square_ex (specht h Y.val) ((isCompleteFamily_specht h).isIrreducible Y)
      (fun g i j => young_real g i.val j.val)
  simp only [(isCompleteFamily_specht h).character_eq_sum V, Complex.re_sum,
    Complex.natCast_re, Complex.natCast_im,
    Complex.mul_re, zero_mul, sub_zero, Law.ex_sum, Law.ex_const_mul, e, mul_one,
    count, family, Nat.cast_sum]

end Six.BlockIndicator
