import Six.OrbitRates

/-! Payment for the two cases of the injection estimate, paper.tex
lines 514–523. The fallback is paid entirely by the failure probability. -/
noncomputable section
open Real Diameter250 Diameter250.Shuffle
open Six.OrbitAverage Six.OrbitSizes Six.OrbitRates Six.OrbitSmall

namespace Six.OrbitPrice

variable {n t m h d b s : ℕ} {a ρ A : ℝ}

theorem price_pos (A : ℝ) (m t h s b : ℕ) : 0 < price A m t h s b := by
  unfold price
  positivity

lemma log_price (p : Band n t) (hm : m ≤ t) (hh : h ≤ t) (hA : 0 ≤ A) :
    log (price A m t h s b) ≤ 2 + 3*s*log (t:ℝ) + 2*rate A s b*log (t:ℝ) := by
  have tp := p.roomy.pos
  have r : 0 ≤ rate A s b := by unfold rate; positivity
  have f : log ((m:ℝ)*t+1) ≤ 3*log (t:ℝ) := by
    have cap : (m:ℝ)*t+1 ≤ 2*(t:ℝ)^2 := by
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) tp.le,
        one_le_pow₀ (n:=2) p.roomy.one.le]
    have l := log_le_log (by positivity) cap
    rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at l
    linarith only [l,p.roomy.L,log_two_lt_d9]
  have g : log ((h:ℝ)+1) ≤ 2*log (t:ℝ) := by
    have cap : (h:ℝ)+1 ≤ 2*(t:ℝ) := by linarith only [Nat.cast_le (α:=ℝ) |>.mpr hh,p.roomy.one]
    have l := log_le_log (by positivity) cap
    rw [log_mul (by norm_num) tp.ne'] at l
    linarith only [l,p.roomy.L,log_two_lt_d9]
  rw [price,log_mul (by norm_num) (by positivity),log_mul (by positivity)
      (by positivity),log_pow,log_rpow (by positivity)]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
    mul_le_mul_of_nonneg_left f (Nat.cast_nonneg s),mul_le_mul_of_nonneg_left g r]

variable (z : Sizes n t h d b s m a)
include z

theorem success (cap : a ≤ 0.00383) (pos : 0 ≤ ρ)
    (eff : 2*ρ*(a+0.000015) ≤ 0.999*0.0039) :
    price ((n:ℝ)^ρ) m t h s b ≤ exp (amount n t / 10^8) := by
  have l := z.band.roomy.plus
  have y := z.band.positive
  have v : 10^10*log (t:ℝ) ≤ (m:ℝ) := by
    linarith only [z.low,l,mul_le_mul_of_nonneg_right z.band.roomy.long l.le]
  have e : 10^10 ≤ amount n t := by
    have h : 10^10 ≤ log (t:ℝ)^5 := (by linarith only [z.band.roomy.long] :
      10^10 ≤ log (t:ℝ)).trans (le_self_pow₀ (by linarith only [z.band.roomy.L]) (by decide))
    linarith only [z.band.enough_small,h]
  rw [← log_le_log_iff (price_pos _ _ _ _ _ _) (by positivity),log_exp]
  refine (log_price z.band z.len_le z.width_le (by positivity)).trans ?_
  linarith only [z.cap,mul_le_mul_of_nonneg_right cap y.le,
    mul_le_mul_of_nonneg_left v (Nat.cast_nonneg s),
    mul_le_mul_of_nonneg_right (rate_le z pos eff (by norm_num)) l.le,enough z.band,e]

theorem failed (cap : a ≤ 0.00383) :
    price n 1 t h (s*m) (b*m) ≤ exp (10 * pay t) := by
  have p := z.band.roomy
  have l := p.plus
  have ht := p.size
  rw [← log_le_log_iff (price_pos _ _ _ _ _ _) (by positivity),log_exp]
  refine (log_price z.band (by omega) z.width_le (Nat.cast_nonneg _)).trans ?_
  have u : (t:ℝ)^(0.99:ℝ) * log (t:ℝ) ≤ pay t := mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by linarith only [p.L]) (by decide)) (by positivity)
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right (inserted z cap) l.le,
    mul_le_mul_of_nonneg_right (failure_rate z cap) l.le,u,pay_large z.band]

theorem rare (cap : a ≤ 0.00383) : loss d s m ≤ exp (-10*pay t) := by
  have p := z.band.roomy
  have l := p.plus
  have e := tail z
  have mp := z.mp
  have q := pay_large z.band
  have y : log (t:ℝ) ≤ pay t :=
    (le_self_pow₀ (by linarith only [p.L]) (by decide : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_rpow p.one.le (by norm_num)))
  have hz : log (m:ℝ) ≤ pay t :=
    (log_le_log (by positivity) (Nat.cast_le.mpr z.len_le)).trans y
  have hs : (s:ℝ) ≤ pay t := by
    have one : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr mp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) one).trans
      ((inserted z cap).trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by linarith only [p.L]))))
  have lo : (m:ℝ)*exp (-(d:ℝ)/(2*m)) ≤ exp (-50*pay t) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_exp,log_exp,show -(d:ℝ)/(2*m) = -2 * ((d:ℝ)/(4*m)) by ring]
    linarith only [e,hz,q]
  have hi : (2:ℝ)^s * exp (-(d:ℝ)/(4*m)) ≤ exp (-50*pay t) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_exp,log_exp,log_pow,neg_div]
    linarith only [e,hs,q,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) s)]
  refine (add_le_add lo hi).trans ?_
  rw [← two_mul,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_exp,log_exp]
  linarith only [q,log_two_lt_d9]

end Six.OrbitPrice
