import Improved.Factor

noncomputable section
open Real GroupDiameter
namespace Diameter250.Faster.Independent.SharpClimb

variable {n t v h : ℕ}

def Ready (n t : ℕ) := (8/100:ℝ) * log (n:ℝ) ≤ log (t:ℝ)

structure Jump (n t v h : ℕ) : Prop where
  up : t < v
  gap : (v:ℝ) + t / 10^18 ≤ 10000000*h
  size : 100000000*10000000*h ≤ 100000006*t
  cost : 2 * (↑(10000000*h-t) : ℝ) * log n ≤ (9999999/10000000:ℝ) * log t * h
  progress : log (log t) + 4999997 / (10^14 * log (n:ℝ)) ≤ log (log v)

lemma Jump.le (step : Jump n t v h) : v ≤ 10000000*h := by
  have r : (v:ℝ) ≤ 10000000*h := by linarith only [step.gap, Nat.cast_nonneg (α:=ℝ) t]
  exact_mod_cast r

lemma progress {L X V : ℝ} (hl : 10^12 ≤ L) (hx : 0 < X)
    (hv : X + 4999998/10^14*(X/L) ≤ V) :
    log X + 4999997/(10^14*L) ≤ log V := by
  have l : 0 < L := by linarith
  have v : 0 < V := lt_of_lt_of_le (by positivity) hv
  apply Diameter250.Fast.log_step hx v
  have sign : 0 ≤ 1 - 4999997/(10^14*L) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith only [hl]))
  apply le_trans _ (mul_le_mul_of_nonneg_left hv sign)
  field_simp
  linarith only [hl, hx, mul_le_mul_of_nonneg_right hl hx.le]


end Diameter250.Faster.Independent.SharpClimb
