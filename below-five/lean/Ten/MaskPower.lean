import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The Cayley transform of a positive contraction at integer times

Its consecutive increments decrease, so the cost per unit time after
two steps is at most that at two steps.
-/

namespace Ten.Reference

noncomputable def valAt (t : ℝ) (k : ℕ) := (1 - t^k)/(1 + t^k)

variable {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)

include ht in
theorem diff_val (i : ℕ) :
    valAt t (i+1) - valAt t i =
      2*t^i*(1-t) / ((1+t^i)*(1+t^(i+1))) := by
  unfold valAt
  field_simp
  ring

include ht hu

theorem drop_val (i : ℕ) :
    valAt t (i+2) - valAt t (i+1) ≤ valAt t (i+1) - valAt t i := by
  rw [diff_val ht,diff_val ht,div_le_div_iff₀ (by positivity) (by positivity)]
  have e : t*(1+t^i) ≤ 1+t^(i+2) := by
    have q := mul_nonneg (sub_nonneg.mpr hu)
      (sub_nonneg.mpr (pow_le_one₀ ht hu (n:=i+1)))
    rw [pow_succ] at q
    rw [pow_add]
    nlinarith
  have l := mul_le_mul_of_nonneg_left e
    (show (0:ℝ) ≤ 2*t^i*(1-t)*(1+t^(i+1)) from mul_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (by positivity))
  simp only [pow_succ] at l ⊢
  linarith

theorem scale_val {k : ℕ} (hk : 2 ≤ k) :
    2 * valAt t k ≤ (k:ℝ) * valAt t 2 := by
  have low (i : ℕ) : valAt t (i+2) - valAt t (i+1) ≤ valAt t 2 - valAt t 1 := by
    induction i with
    | zero => exact le_rfl
    | succ i h => exact (drop_val ht hu (i+1)).trans h
  have hv : valAt t 0 = 0 := by simp [valAt]
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ i hi ih =>
    have h : valAt t (i+1) - valAt t i ≤ valAt t 2 - valAt t 1 := by
      simpa only [show i-1+2 = i+1 by omega, show i-1+1 = i by omega] using low (i-1)
    rw [Nat.cast_succ]
    linarith [drop_val ht hu 0]

end Ten.Reference

#print axioms Ten.Reference.scale_val
