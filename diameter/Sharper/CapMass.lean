import CapBase
import JoinMeans

/-! Putting one input in the output slot preserves the mean as mass and
preserves the proportion of positive entries. -/
namespace Diameter250.Faster.Independent.CapMass
open Core CapBase Finset

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]

private theorem ex_rest_fill (c : P) (F : Input P n → ℝ) :
    (unif (Input (Rest c) n)).ex (fun z =>
      (unif (Fin n)).ex (fun i => F (fill c i z))) = (unif (Input P n)).ex F :=
  (Law.ex_comm (unif (Input (Rest c) n)) (unif (Fin n))
    (fun z i => F (fill c i z))).trans (JoinMeans.ex_fill c F).symm

theorem mass_output (c : P) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z) :
    mass (output c J) = (unif (Input P n)).ex J := by
  rw [mass, ← ex_rest_fill c J]
  apply Law.ex_congr
  intro z
  rw [ex_unif, Fintype.card_fin, sum_div]
  exact sum_congr rfl fun i _ =>
    Real.sq_sqrt (div_nonneg (hJ (fill c i z)) (Nat.cast_nonneg n))

theorem support_output (c : P) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z) :
    (unif (Input (Rest c) n)).ex (fun z =>
      (unif (Fin n)).ex (fun i => if 0 < output c J z i then (1 : ℝ) else 0)) =
    (unif (Input P n)).ex (fun z => if 0 < J z then (1 : ℝ) else 0) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [← ex_rest_fill c (fun z => if 0 < J z then (1 : ℝ) else 0)]
  apply Law.ex_congr
  intro z
  apply Law.ex_congr
  intro i
  rcases (hJ (fill c i z)).eq_or_lt with hz | hz
  · simp [output, ← hz]
  · have ho : 0 < output c J z i := Real.sqrt_pos_of_pos (div_pos hz hn)
    rw [if_pos ho, if_pos hz]

end Diameter250.Faster.Independent.CapMass
