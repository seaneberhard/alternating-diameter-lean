import SharpStep

noncomputable section
open Real GroupDiameter
namespace Diameter250.Faster.Independent.SharpClimb

variable {n t h : ℕ}

lemma room_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    10^25 * log (n:ℝ) ≤ (t:ℝ)^(1/10000000:ℝ) := by
  have l := hn.plus
  have hp := past.t_pos
  apply le_trans (b := log (n:ℝ)^2)
  · linarith only [mul_le_mul_of_nonneg_right hn.long l.le,l]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
  unfold Ready at ready
  push_cast
  linarith only [ready,hn.logs,hn.ll]

lemma ample (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    10^25 * log (n:ℝ) ≤ (t:ℝ) := by
  have x : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (le_trans (by decide) past.two_le)
  exact (room_power hn past ready).trans (by
    simpa only [Real.rpow_one] using
      (rpow_le_rpow_of_exponent_le x (by norm_num : (1:ℝ)/10000000 ≤ 1)))

lemma cost_room (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    {θ : ℝ} (small : θ ≤ 3*(t:ℝ)^(9999999/10000000:ℝ)) (hh : h+1 ≤ n) :
    120000000 * (n:ℝ)^2 * (h+1:ℝ)^θ ≤ exp (t/10^19) / t := by
  have tp := past.t_pos
  have np := hn.pos
  have l := hn.plus
  have top : θ * log (h+1:ℝ) ≤ 3*(t:ℝ)^(9999999/10000000:ℝ)*log n :=
    mul_le_mul small (log_le_log (by positivity) (by exact_mod_cast hh))
      (log_nonneg (by simp)) (by positivity)
  have lim := mul_le_mul_of_nonneg_left (room_power hn past ready)
    (by positivity : 0 ≤ (t:ℝ)^(9999999/10000000:ℝ))
  rw [← Real.rpow_add tp, show (9999999:ℝ)/10000000+1/10000000 = 1 by norm_num, Real.rpow_one] at lim
  rw [le_div_iff₀ tp,← log_le_iff_le_exp (by positivity)]
  simp only [log_mul (by positivity : (120000000:ℝ) * (n:ℝ)^2 * (h+1:ℝ)^θ ≠ 0) tp.ne',
    log_mul (by positivity : (120000000:ℝ) * (n:ℝ)^2 ≠ 0)
      (by positivity : (h+1:ℝ)^θ ≠ 0),
    log_mul (by norm_num : (120000000:ℝ) ≠ 0) (by positivity : (n:ℝ)^2 ≠ 0),
    log_pow,log_rpow (by positivity : 0 < (h+1:ℝ)),Nat.cast_ofNat]
  linarith only [lim,top,ample hn past ready,past.log_le, hn.L,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<120000000)]

lemma collapse (hn : Room n) {θ : ℝ} (p : 0 ≤ θ) :
    10000000 * (1+2*(4*(n:ℝ)^2*(h+1:ℝ)^θ*(h+1:ℝ)^(2*h.sqrt))) ≤
      120000000 * (n:ℝ)^2 * (h+1:ℝ)^(θ+↑(2*h.sqrt:ℕ):ℝ) := by
  have hi : 1 ≤ (h+1:ℝ) := by simp
  have x := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hn.one.le)
    (one_le_mul_of_one_le_of_one_le (one_le_rpow hi p) (one_le_pow₀ (n:=2*h.sqrt) hi))
  rw [Real.rpow_add (by positivity),Real.rpow_natCast]
  linarith only [x]


end Diameter250.Faster.Independent.SharpClimb
