import SharpClimb

/-! Use the same consecutive powers starting at t ≥ n^.001.
Only the lower endpoint in the rounding and error estimates changes. -/
noncomputable section
open Real Equiv Equiv.Perm GroupDiameter Finset
namespace Diameter250.Faster.Independent.LowClimb
open SharpClimb

variable {n t v h m : ℕ} {ν : Law (Perm (Fin n))}

def Ready (n t : ℕ) := (1/1000:ℝ) * log (n:ℝ) ≤ log (t:ℝ)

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

theorem exists_jump (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    ∃ v h, Jump n t v h := by
  let x := log (t:ℝ)/log (n:ℝ)
  have l := hn.plus
  have tp := past.t_pos
  have xlo : 1/1000 ≤ x := by
    apply (le_div_iff₀ l).mpr
    unfold Ready at ready
    linarith only [ready]
  have xhi : x ≤ 1 := (div_le_one l).mpr past.log_le
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) xlo
  have r0 : Diameter250.Fast.Ready n t := by
    unfold Diameter250.Fast.Ready
    unfold Ready at ready
    linarith only [ready, l]
  have many : (10:ℝ)^50 ≤ t := by
    linarith only [Diameter250.Fast.ample hn past r0, hn.long]
  let b := 4999998/10^14*x
  have bp : 0 < b := by unfold b; positivity
  have good : 0 < 1-b := by unfold b; linarith only [xhi]
  let v : ℕ := ⌈t/(1-b)⌉₊
  have vlo : (t:ℝ) ≤ (1-b)*v := (div_le_iff₀' good).mp (Nat.le_ceil _)
  have vp : 0 < (v:ℝ) := pos_of_mul_pos_right (tp.trans_le vlo) good.le
  have vhi : (v:ℝ) - t ≤ 4999998/10^14*x*v + 1 := by
    have c := Nat.ceil_lt_add_one (show 0 ≤ t/(1-b) by positivity)
    change (v:ℝ) < _ at c
    have d := mul_lt_mul_of_pos_right c good
    rw [add_mul,div_mul_cancel₀ _ good.ne'] at d
    change (v:ℝ)-t ≤ b*v+1
    linarith only [d,bp]
  have tv : t < v := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [vlo,mul_pos bp vp]
  let h : ℕ := ⌈((v:ℝ)+t/10^18)/10000000⌉₊
  have gap : (v:ℝ) + t/10^18 ≤ 10000000*h :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 10000000)).mp (Nat.le_ceil _)
  have hi : 10000000*(h:ℝ) ≤ (v:ℝ)+t/10^18+10000000 := by
    have c : (h:ℝ) < ((v:ℝ)+t/10^18)/10000000+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [c]
  have v2 : (v:ℝ) ≤ 10000000*h := by linarith only [gap,tp]
  have th : (t:ℝ) ≤ 10000000*h := (Nat.cast_le.mpr tv.le).trans v2
  have step : 10000000*(h:ℝ)-t ≤ 4999999/10^14 * x * (10000000*h) := by
    linarith only [hi,vhi,mul_le_mul_of_nonneg_left v2 xp.le,
      mul_le_mul_of_nonneg_right xlo (show (0:ℝ) ≤ 10000000*h by positivity), th, many]
  have size : 100000000*10000000*h ≤ 100000006*t := by
    have z := mul_le_mul_of_nonneg_right xhi (Nat.cast_nonneg (α:=ℝ) h)
    have u : 100000000*10000000*(h:ℝ) ≤ 100000006*t := by linarith only [z,step,Nat.cast_nonneg (α:=ℝ) h]
    exact_mod_cast u
  refine ⟨v,h,tv,gap,size,?_,?_⟩
  · have nat : t ≤ 10000000*h := by exact_mod_cast th
    rw [Nat.cast_sub nat,Nat.cast_mul,Nat.cast_ofNat]
    have e : x*log (n:ℝ) = log (t:ℝ) := div_mul_cancel₀ _ l.ne'
    have a := mul_le_mul_of_nonneg_right step l.le
    rw [← e]
    linarith only [a,mul_nonneg (mul_nonneg xp.le l.le) (Nat.cast_nonneg (α:=ℝ) h)]
  exact progress (by linarith only [hn.long]) (zero_lt_one.trans_le past.one_le_log_t)
    (Diameter250.Fast.log_step tp vp vlo)

lemma added (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples (10000000*h) (ν^10000000) ≤ exp (t/10^19) / t := by
  have h1 := step.up
  have h2 := step.le
  have h3 := step.size
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have cost : (n:ℝ)^(2*(↑(10000000*h-t):ℝ)/h) ≤ (t:ℝ)^(9999999/10000000:ℝ) := by
    rw [Real.rpow_def_of_pos hn.pos,Real.rpow_def_of_pos past.t_pos,
      Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [step.cost]
  have slots : t+(10000000*h-t) = 10000000*h := by omega
  have a := cycle_price (j:=10000000*h-t) (h:=h) pd mixes hn.pos
    (by omega) (by omega) (by omega) (by omega)
  rw [slots] at a
  have b : (h.sqrt:ℝ) ≤ (t:ℝ)^(9999999/10000000:ℝ) := by
    apply le_trans _ (rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (show 1 ≤ t by have := past.two_le;omega))
      (by norm_num : (1:ℝ)/2 ≤ 9999999/10000000))
    rw [←Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' h).trans (show h ≤ t by omega)
  apply (a.trans (collapse hn (by positivity))).trans
  apply cost_room hn past ready _ (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [b,cost]

lemma pd_step (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples v (ν^10000000) ≤ 2 := by
  have tp := past.t_pos
  apply (shortened past step third pd mixes).trans
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (added hn past ready step third pd mixes) (Real.exp_pos _).le)).trans
  rw [Real.exp_neg]
  have many : (100000000:ℝ) ≤ t := by
    linarith only [ample hn past ready, hn.L]
  field_simp
  linarith only [many]

lemma lift_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n) (pd : PositiveDefinite ν)
    (mix : Mixes (ν^m) t) : Mixes (ν^(longer m)) v := by
  let k := (m+9999998)/9999999
  have before : Mixes (ν^(k*9999999)) t := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k*9999999 by unfold k;omega)
    rw [hj,pow_add]
    exact mix.mul_right _
  have old := before.collisions_le
  rw [Diameter250.Fast.collision_power pd, pow_mul] at old
  have vo := step.le
  have vs := step.size
  refine ⟨by omega,?_⟩
  rw [longer,Diameter250.Fast.collision_power pd, mul_comm 10000000,pow_mul]
  exact pd_step hn past ready step third ((pd.pow 2).pow k) old

theorem climb {t : ℕ} (hn : Room n) (past : PastThreshold n t)
    (ready : (1/1000:ℝ) * log (n:ℝ) ≤ log (t:ℝ)) (m : ℕ) :
    ∃ q : ℕ, log ((q:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) +
        2000002/1000000 * log (n:ℝ) * (log (log n) - log (log t)) ∧
      ∀ ν : Law (Perm (Fin n)), PositiveDefinite ν → Mixes (ν^m) t → Mixes (ν^q) (n/3) := by
  by_cases third : 3*t ≤ n
  · obtain ⟨v,h,step⟩ := exists_jump hn past ready
    have more := step.up
    have top : v ≤ n := by have := step.le; have := step.size; omega
    have next_ready : Ready n v := le_trans ready (log_le_log past.t_pos (Nat.cast_le.mpr more.le))
    obtain ⟨q,hq,rest⟩ := climb (t:=v) hn (past.mono more.le top) next_ready (longer m)
    refine ⟨q, ?_,fun ξ pd hξ => rest _ pd (lift_power hn past ready step third pd hξ)⟩
    have inc := (div_le_iff₀ (by have := hn.plus;positivity : (0:ℝ) < 10^14*log (n:ℝ))).mp
      (show 4999997/(10^14*log (n:ℝ)) ≤ log (log v) - log (log t) by linarith only [step.progress])
    linarith only [hq,inc,next_price m]
  refine ⟨m,?_,fun _ _ u => u.mono (by omega)⟩
  exact le_add_of_nonneg_right (mul_nonneg (by have := hn.plus;positivity)
    (sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le past.one_le_log_t) past.log_le)))
termination_by n-t
decreasing_by omega


end Diameter250.Faster.Independent.LowClimb
end
