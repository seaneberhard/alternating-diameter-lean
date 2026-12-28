import Improved.Scale

/-! A finite bound for the resets at the early fixed-letter stop of
paper.tex 3230–3241. The logarithmic potential has slope 30 up to
(log n)^100 and slope 6 above it. -/
noncomputable section
namespace Six.BlockStopPotential
open Real Diameter250 Babai.Alt

variable {n p t : ℕ}

def K (n p : ℕ) : ℝ :=
  exp (6 * log (p:ℝ) + 24 * min (log (p:ℝ)) (100 * max 0 (log (log (n:ℝ)))))

theorem one_le (n p : ℕ) : 1 ≤ K n p := by
  unfold K
  apply one_le_exp_iff.mpr
  have h₁ := log_natCast_nonneg p
  have h₂ := le_max_left (0:ℝ) (log (log (n:ℝ)))
  exact add_nonneg (mul_nonneg (by norm_num) h₁)
    (mul_nonneg (by norm_num) (le_min h₁ (mul_nonneg (by norm_num) h₂)))

theorem upper (hn : Room n) (hp : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ)) :
    K n p ≤ (n:ℝ)^(0.064:ℝ) := by
  have hlog : log (p:ℝ) ≤ 0.0105 * log (n:ℝ) := by
    rcases p.eq_zero_or_pos with h|h
    · rw [h, Nat.cast_zero, log_zero]
      exact mul_nonneg (by norm_num) hn.plus.le
    have ht := Real.log_le_log (Nat.cast_pos.mpr h) hp
    rwa [log_rpow hn.pos] at ht
  have hll : 0 ≤ log (log (n:ℝ)) := log_nonneg (by linarith only [hn.long])
  rw [← log_le_log_iff (lt_of_lt_of_le zero_lt_one (one_le n p)) (rpow_pos_of_pos hn.pos _),
    K, log_exp, log_rpow hn.pos, max_eq_right hll]
  linarith only [hlog, hn.logs, hll, min_le_right (log (p:ℝ)) (100 * log (log (n:ℝ)))]

theorem step (hn : Room n) (hl : 10^9 ≤ log (log (n:ℝ))) (hp : start n < p)
    (ht : (t:ℝ) ≤ 1000000 * (p:ℝ)^(0.217:ℝ) * log (n:ℝ)) :
    t < p ∧ (100000 * (p:ℝ) * log (n:ℝ)) * (K n t * log (n:ℝ)^3 * (p:ℝ)^3) ≤ K n p := by
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hp)
  have hL := hn.plus
  have hll : 0 ≤ log (log (n:ℝ)) := by linarith only [hl]
  have hlow : 2 * log (log (n:ℝ)) ≤ log (p:ℝ) := by
    have h := log_le_log (pow_pos hL 2) ((start_sq n).trans (Nat.cast_le.mpr hp.le))
    simpa only [log_pow, Nat.cast_ofNat] using h
  have hsmall : log (t:ℝ) ≤ 1000000 + 0.217 * log (p:ℝ) + log (log (n:ℝ)) := by
    rcases t.eq_zero_or_pos with h|h
    · rw [h, Nat.cast_zero, log_zero]
      linarith only [hlow, hll]
    have h' := log_le_log (Nat.cast_pos.mpr h) ht
    rw [log_mul (by positivity) hL.ne', log_mul (by norm_num) (by positivity),
      log_rpow hpos] at h'
    linarith only [h', log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000)]
  constructor
  · rcases t.eq_zero_or_pos with h|h
    · exact h.symm ▸ (Nat.cast_pos.mp hpos)
    exact Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr h) hpos).mp
      (by linarith only [hl, hlow, hsmall]))
  · have ht0 : 0 < K n t := lt_of_lt_of_le zero_lt_one (one_le n t)
    rw [← log_le_log_iff (by positivity) (lt_of_lt_of_le zero_lt_one (one_le n p)),
      log_mul (by positivity) (by positivity), log_mul (by positivity) hL.ne',
      log_mul (by norm_num) hpos.ne', log_mul (by positivity) (by positivity),
      log_mul ht0.ne' (pow_pos hL 3).ne', log_pow, log_pow, K, K, log_exp, log_exp, max_eq_right hll]
    push_cast
    have h5 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100000)
    rcases le_total (log (p:ℝ)) (100 * log (log (n:ℝ))) with h|h
    · rw [min_eq_left h]
      linarith only [h5, hl, hlow, hsmall, min_le_left (log (t:ℝ)) (100 * log (log (n:ℝ)))]
    · rw [min_eq_right h]
      linarith only [h5, hl, h, hsmall, min_le_right (log (t:ℝ)) (100 * log (log (n:ℝ)))]

end Six.BlockStopPotential
