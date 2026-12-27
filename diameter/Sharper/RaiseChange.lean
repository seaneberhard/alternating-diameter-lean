import StarBase
import KerError

/-! Variation of the doubly clipped square after normalising the output measure. -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.RaiseChange
open Core StarBase

private lemma coord {r : ℝ} (hr : 0 < r) (x y T W : ℝ) :
    |min (max 0 (r * x ^ 2 - T)) W - min (max 0 (r * y ^ 2 - T)) W| ≤
      r * |max 0 (x ^ 2 - T / r) - max 0 (y ^ 2 - T / r)| := by
  have h (z : ℝ) : max 0 (r * z ^ 2 - T) = r * max 0 (z ^ 2 - T / r) := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_sub, mul_div_cancel₀ T hr.ne']
  rw [h x, h y]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_pos hr]
  · rw [sub_self, abs_zero]
    positivity

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] {X : Arr P n} {L T W : ℝ}

theorem compare (X : Arr P n) (T W : ℝ) (g : A n) :
    changeF (fun z a => min (max 0 ((n:ℝ) * X z a ^ 2 - T)) W) g ≤
      variation (ker X (T / n)) g := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine Law.ex_mono _ fun z => ?_
  rw [ex_unif, Fintype.card_fin, div_le_iff₀ hn, mul_comm _ (n : ℝ), mul_sum]
  exact sum_le_sum fun i _ => coord hn (X z i) (shift X g z i) T W

theorem «change» [DecidableEq P] (hx : lines X L) (μ : Law (A n)) :
    μ.ex (changeF (fun z a => min (max 0 ((n:ℝ) * X z a ^ 2 - T)) W)) ≤
      2 * Real.sqrt (L * μ.ex (err X)) := by
  rcases le_or_gt L 0 with h | h
  · have hz (z : Input P n) (a : Fin n) : X z a ^ 2 = 0 := by
      exact le_antisymm ((single_le_sum (f := fun i => X z i ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ a)).trans ((hx.1 z).trans h)) (sq_nonneg _)
    refine le_trans (b := (0:ℝ)) (μ.ex_le_const fun g => ?_) (by positivity)
    unfold changeF shift
    simp only [hz, sub_self, abs_zero, Law.ex_const, le_refl]
  · have hm : mass X ≤ L := Law.ex_le_const _ hx.1
    refine (μ.ex_mono (compare X T W)).trans ?_
    exact KerError.optimize h (fun _ ht => KerError.ex_ker hm ht μ)

end Diameter250.Faster.Independent.RaiseChange
end
