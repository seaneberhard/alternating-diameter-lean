import Improved.FastTrace

/-!
# A sequence of consecutive-power comparisons

Round the current length up to a multiple of 255, then add one 255th.
Adding a fixed 65536 to the length pays all the rounding costs.
-/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN Matrix
namespace Diameter250.Fast
variable {n t v h m u : ℕ} {a p : ℝ} {ν : Law (Perm (Fin n))}

lemma collision_power (pd : PositiveDefinite ν) (t u : ℕ) :
    collisions t (ν^u) = fixedTuples t ((ν^2)^u) := by
  rw [collisions_eq_fixedTuples,fixedTuples_eq_tr,fixedTuples_eq_tr,tr,tr,
    transform_symmetrize,←pow_mul, mul_comm 2 u,pow_mul,sq (ν^u),map_mul]
  rw [((pd.pow u) (UnitaryRep.tuples n t)).1.eq]

def longer (m : ℕ) := 256*((m+254)/255)

lemma lift_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n) (pd : PositiveDefinite ν)
    (mix : Mixes (ν^m) t) : Mixes (ν^(longer m)) v := by
  let k := (m+254)/255
  have before : Mixes (ν^(k*255)) t := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k*255 by unfold k;omega)
    rw [hj,pow_add]
    exact mix.mul_right _
  have old := before.collisions_le
  rw [collision_power pd, pow_mul] at old
  have vo := step.le
  have vs := step.size
  refine ⟨by omega,?_⟩
  rw [longer,collision_power pd, mul_comm 256,pow_mul]
  exact pd_step hn past ready step third ((pd.pow 2).pow k) old

private lemma log_ratio : log (256/255:ℝ) ≤ 39141/10000000 := by
  have h : (256/255:ℝ) ≤ (1 + (39141/10000000:ℝ)/64)^64 := by norm_num
  have z := Real.log_le_log (by norm_num) h
  rw [Real.log_pow,Nat.cast_ofNat] at z
  linarith only [z, Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 1 + (39141/10000000:ℝ)/64)]

lemma next_price (m : ℕ) :
    log ((longer m:ℝ)+65536) ≤ log ((m:ℝ)+65536) + 39141/10000000 := by
  have p : (0:ℝ) < m+65536 := by positivity
  have e : 255*((longer m:ℝ)+65536) ≤ 256*((m:ℝ)+65536) := by
    exact_mod_cast (show 255*(longer m+65536) ≤ 256*(m+65536) by unfold longer;omega)
  have h : ((longer m:ℝ)+65536)/(m+65536) ≤ 256/255 := (div_le_iff₀ p).mpr
    (by linarith only [e])
  have q := (Real.log_le_log (by positivity) h).trans log_ratio
  rw [log_div (by positivity) p.ne'] at q
  linarith only [q]

lemma climb {t : ℕ} (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) (m : ℕ) :
    ∃ q : ℕ, log ((q:ℝ)+65536) ≤ log ((m:ℝ)+65536) +
        20073/10000 * log (n:ℝ) * (log (log n) - log (log t)) ∧
      ∀ ν : Law (Perm (Fin n)), PositiveDefinite ν → Mixes (ν^m) t → Mixes (ν^q) (n/3) := by
  by_cases third : 3*t ≤ n
  · obtain ⟨v,h,step⟩ := exists_jump hn past ready
    have more := step.up
    have top : v ≤ n := by have := step.le; have := step.size; omega
    have next_ready : Ready n v := le_trans ready (log_le_log past.t_pos (Nat.cast_le.mpr more.le))
    obtain ⟨q,hq,rest⟩ := climb (t:=v) hn (past.mono more.le top) next_ready (longer m)
    refine ⟨q, ?_,fun ξ pd hξ => rest _ pd (lift_power hn past ready step third pd hξ)⟩
    have inc := (div_le_iff₀ (by have := hn.plus;positivity : (0:ℝ) < 100000*log (n:ℝ))).mp
      (show 195/(100000*log (n:ℝ)) ≤ log (log v) - log (log t) by linarith only [step.progress])
    linarith only [hq,inc,next_price m]
  refine ⟨m,?_,fun _ _ u => u.mono (by omega)⟩
  exact le_add_of_nonneg_right (mul_nonneg (by have := hn.plus;positivity)
    (sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le past.one_le_log_t) past.log_le)))
termination_by n-t
decreasing_by omega

lemma factor_count (past : PastThreshold n t) (ha : 0 < a)
    (hl : a * log (n:ℝ) ≤ log (t:ℝ)) {q : ℕ}
    (steps : log ((q:ℝ)+65536) ≤ log ((↑(1:ℕ):ℝ)+65536) +
        20073/10000 * log (n:ℝ) * (log (log n) - log (log t))) :
    (q:ℝ) ≤ 65537*(n:ℝ)^(20073/10000 * log (1/a)) := by
  have l := past.log_n_pos
  have diff : log (log n) - log (log t) ≤ log (1/a) := by
    rw [one_div, log_inv]
    have b := log_le_log (mul_pos ha l) hl
    rw [log_mul ha.ne' l.ne'] at b
    linarith only [b]
  apply le_trans (show (q:ℝ) ≤ (q:ℝ)+65536 by linarith)
  rw [← log_le_log_iff (by positivity) (by have := past.n_pos;positivity),
      log_mul (by norm_num) (rpow_pos_of_pos past.n_pos _).ne',log_rpow past.n_pos]
  rw [show (↑(1:ℕ):ℝ)+65536=65537 by norm_num] at steps
  linarith only [steps,mul_le_mul_of_nonneg_left diff l.le]

end Diameter250.Fast
