import CapBase
import JoinMeans

namespace Diameter250.Faster.Independent.CapErr
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.CapBase
open Real Finset

private lemma sqrt_diff_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (√u - √v)^2 ≤ |u - v| := by
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have t := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg u)
    linarith only [t, sq_sqrt hu, sq_sqrt hv]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have t := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg v)
  linarith only [t, sq_sqrt hu, sq_sqrt hv]

/-- Counting the outputs of the normalised square root and averaging the
remaining inputs costs at most the mean absolute change of J. -/
theorem err_output {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    (c : P) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z) (g : Babai.Alt.A n) :
    err (output c J) g ≤ (unif (Input P n)).ex (fun z => |J z - J (move g z)|) := by
  have hf (i : Fin n) (y : Input (Rest c) n) :
      fill c (g.val i) (move g y) = move g (fill c i y) := by
    funext j
    by_cases h : j = c <;> simp [move, fill, h]
  let F : Input P n → ℝ := fun z => |J z - J (move g z)|
  have havg : (unif (Input P n)).ex F =
      (unif (Input (Rest c) n)).ex (fun y => ∑ i : Fin n, F (fill c i y) / (n : ℝ)) := by
    rw [JoinMeans.ex_fill c F, Law.ex_comm _ _ (fun i y => F (fill c i y))]
    apply Law.ex_congr
    intro y
    rw [ex_unif, Fintype.card_fin, sum_div]
  refine le_trans ?_ havg.symm.le
  unfold err Core.dist shift output
  refine Law.ex_mono _ fun y => sum_le_sum fun i _ => ?_
  rw [hf]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply (sqrt_diff_sq (div_nonneg (hJ (fill c i y)) hn)
    (div_nonneg (hJ (move g (fill c i y))) hn)).trans_eq
  simp only [F, ← sub_div, abs_div, abs_of_nonneg hn]

end Diameter250.Faster.Independent.CapErr
