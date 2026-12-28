import Six.OrbitSizes

/-! Comparison of the two cycle-counting factors and of the small-block
error with the available savings, paper.tex lines 514–523. -/
noncomputable section
open Real Diameter250 Diameter250.Shuffle
open Six.OrbitAverage Six.OrbitSizes

namespace Six.OrbitRates

variable {n t m h d b s : ℕ} {a ρ : ℝ}

def pay (t : ℕ) := (t:ℝ)^(0.99:ℝ)*log (t:ℝ)^2

lemma dist (p : Band n t) : distance n t ≤ 0.5001*log (t:ℝ) := by
  have h := log_le_log p.roomy.pos
    (show (t:ℝ) ≤ (1000*log (n:ℝ))^2 from (Nat.lt_ceil.mp p.below).le)
  rw [log_pow,log_mul (by norm_num) p.tall.plus.ne'] at h
  push_cast at h
  unfold distance
  linarith only [h,p.tall.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]

lemma amount_eq (p : Band n t) : amount n t = exp (distance n t)*distance n t := by
  have e : exp (distance n t) = (t:ℝ)/log (n:ℝ) := by
    rw [distance,Real.exp_sub,exp_log p.roomy.pos,exp_log p.tall.plus]
  rw [amount,e]
  ring

lemma upper (p : Band n t) : amount n t ≤ (t:ℝ)^(0.99:ℝ) := by
  rw [amount_eq p]
  have dp := zero_lt_one.trans_le p.room
  rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos p.roomy.pos _),
      log_mul (by positivity) dp.ne',log_exp,log_rpow p.roomy.pos]
  linarith only [dist p,log_le_log dp p.dist_le,p.roomy.logs,p.roomy.plus]

lemma enough (p : Band n t) :
    10^10 * log (t:ℝ) * exp (0.999 * distance n t) ≤ amount n t := by
  rw [amount_eq p]
  refine le_trans ?_ (le_mul_of_one_le_right (exp_pos _).le p.room)
  have z := p.roomy.plus
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_mul (by positivity)
    (by positivity),log_mul (by norm_num) z.ne',log_exp]
  rw [log_pow]
  push_cast
  have c := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  have h : log (log (t:ℝ)) ≤ 0.00001 * log (t:ℝ) := by
    linarith only [p.roomy.logs,z]
  linarith! only [c,h,p.buffer,p.roomy.long]

lemma pay_large (p : Band n t) : 1 ≤ pay t := by
  unfold pay
  exact one_le_mul_of_one_le_of_one_le (one_le_rpow p.roomy.one.le (by norm_num))
    (one_le_pow₀ (by linarith only [p.roomy.L]))

variable (z : Sizes n t h d b s m a)
include z

lemma tail : 100*pay t ≤ (d:ℝ)/(4*m) := by
  have mp := z.mp
  have l := z.band.roomy.plus
  have gain : 2*10^9*log (t:ℝ)^6 ≤ log (t:ℝ)^10 := by
    rw [show (10:ℕ)=4+6 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right
      ((by linarith only [z.band.roomy.long] : 2*10^9 ≤ log (t:ℝ)).trans
      (le_self_pow₀ (by linarith only [z.band.roomy.L]) (by decide))) (by positivity)
  have fund : 2*10^9*log (t:ℝ)^6*(t:ℝ)^(0.99:ℝ) ≤ t := by
    apply (mul_le_mul_of_nonneg_right gain (by positivity : 0 ≤ (t:ℝ)^(0.99:ℝ))).trans
    exact (z.band.roomy.power (by norm_num : (0.99:ℝ)+1/10^12 ≤ 1)).trans (rpow_one _).le
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 10^6*(m:ℝ))
  have hi := pow_le_pow_left₀ (Nat.cast_nonneg m) z.high 2
  unfold pay
  linarith only [mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ (t:ℝ)^(0.99:ℝ)*log (t:ℝ)^2),fund,z.many,
    show 0 ≤ log (t:ℝ)^6*(t:ℝ)^(0.99:ℝ) by positivity]

lemma rate_le (pos : 0 ≤ ρ) {c : ℝ}
    (eff : 2*ρ*(a+0.000015) ≤ c*0.0039) (pc : 0 ≤ c) :
    rate ((n:ℝ)^ρ) s b ≤ exp (c*distance n t) := by
  have mp := z.mp
  have hp := z.hp
  have lp := z.band.tall.plus
  have dp := zero_lt_one.trans_le z.band.room
  have eq : (h:ℝ) = ((b+s:ℕ):ℝ)*m := by rw [z.width,Nat.cast_mul]
  have unit : 0 < ((b+s:ℕ):ℝ) := by
    exact_mod_cast (show 0 < b+s from (Nat.pos_of_mul_pos_right (z.width ▸ hp : 0 < (b+s)*m)))
  rw [rate, ← Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_def_of_pos z.band.tall.pos, exp_le_exp]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ unit]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr mp : 0 < (m:ℝ))
  have amt : amount n t * log (n:ℝ) = t * distance n t := div_mul_cancel₀ _ lp.ne'
  linarith only [mul_le_mul_of_nonneg_left z.cap
    (by positivity : 0 ≤ 2*ρ*log (n:ℝ)),
    mul_le_mul_of_nonneg_right eff (by positivity : 0 ≤ (t:ℝ)*distance n t),
    mul_le_mul_of_nonneg_left z.wide (by positivity : 0 ≤ c*distance n t),
    congrArg (fun x => c*distance n t*x) eq,
    congrArg (fun x => 2*ρ*(a+0.000015)*x) amt]





lemma failure_rate (cap : a ≤ 0.00383) :
    rate n (s*m) (b*m) ≤ (t:ℝ)^(0.99:ℝ) := by
  have r := rate_le z (ρ:=1) (c:=1.975) (by norm_num) (by linarith only [cap]) (by norm_num)
  rw [rpow_one] at r
  have e : rate n (s*m) (b*m) = rate n s b := by
    have := z.mp
    rw [rate,rate,← Nat.add_mul,Nat.cast_mul,Nat.cast_mul,← mul_assoc,
      mul_div_mul_right _ _ (by positivity)]
  rw [e,Real.rpow_def_of_pos z.band.roomy.pos]
  exact r.trans (exp_le_exp.mpr (by linarith only [dist z.band,z.band.roomy.plus]))

lemma inserted (cap : a ≤ 0.00383) :
    (s:ℝ)*m ≤ (t:ℝ)^(0.99:ℝ) := by
  refine z.cap.trans (le_trans ?_ (upper z.band))
  exact mul_le_of_le_one_left z.band.positive.le (by linarith only [cap])

end Six.OrbitRates
