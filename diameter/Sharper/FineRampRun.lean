import RampJump

/-!
The block argument of RampRun with the exact logarithmic cost per step.
The renewal estimate follows Initial.refresh, retaining its linear bound
in the block width. The last jump costs at most (log n)^10.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Faster.Independent.FineRampRun
open Later (Rich Far stop stop_first)
open Initial (Ample width width_big step_size step)
variable {n k : ℕ} {r R : ℝ} {S : Finset (A n)}

private def budget (n k : ℕ) :=
  exp (10*height n + 103000*((stop n:ℝ) - k + width n))

open Later Initial in
private lemma refresh (hn : Tall n) (base : width n ≤ k) :
    log (log (n:ℝ)^15 * Cheap.boost n k) ≤ 3000*(width n:ℝ) := by
  have l := hn.plus
  have m : height n ≤ (width n:ℝ) := by
    linarith only [width_bound hn,hs hn,lowerH hn]
  have b : (width n:ℝ) ≤ k := Nat.cast_le.mpr base
  have x : 0 < (width n:ℝ) := by linarith only [m,lowerH hn]
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) (width_bound hn) 2
  rw [Real.sq_sqrt l.le] at a
  have z : 100*log (n:ℝ)/k ≤ 2500*(width n:ℝ) := by
    rw [div_le_iff₀ (x.trans_le b)]
    linarith only [a,mul_le_mul_of_nonneg_left b x.le]
  rw [Cheap.boost, log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,←ht hn]
  push_cast
  linarith only [z,m,x]

private lemma charge (hn : Tall n) (base : width n ≤ k) :
    budget n (k+width n) * (log (n:ℝ)^15 * Cheap.boost n k) * step n^width n ≤
      budget n k := by
  have p := hn.plus
  have a := zero_lt_one.trans_le (step_size hn).1
  have z : 0 < Cheap.boost n k := exp_pos _
  unfold budget
  rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp,log_pow,step,log_exp,Nat.cast_add]
  linarith only [refresh hn base]

private lemma reserve (hn : Tall n) (cap : k ≤ stop n+width n) :
    log (n:ℝ)^10 ≤ budget n k := by
  have z : 0 ≤ (stop n:ℝ) - k + width n := by
    have y := Nat.cast_le (α:=ℝ) |>.mpr cap
    rw [Nat.cast_add] at y
    linarith only [y]
  unfold budget
  rw [←log_le_iff_le_exp (pow_pos hn.plus _),log_pow,←Later.ht hn]
  push_cast
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) z)

private lemma pay_jump (hn : Tall n) (cap : k ≤ stop n+width n)
    (hr : 1 ≤ R) (up : budget n k * R ≤ (n:ℝ)^3)
    (jump : R ≤ (n:ℝ)^3 →
      Reaches (ball S (12*(Shuffle.ramp n:ℝ)^2*(2*R+2*R))) (Tuples n (Shuffle.ramp n))) :
    Reaches (ball S (budget n k * R)) (Tuples n (Shuffle.ramp n)) := by
  have q := zero_lt_one.trans_le hr
  have b := reserve hn cap
  have a := (one_le_pow₀ (by linarith only [hn.L])).trans b
  apply (jump ((le_mul_of_one_le_left q.le a).trans up)).mono
  apply ball_mono
  have e : (Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^2 :=
    (Nat.cast_le.mpr (Later.ramp_le hn)).trans (Later.permits_low hn)
  have price : 48*(Shuffle.ramp n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 6 + 2*2 by decide,pow_add,pow_mul]
    exact mul_le_mul (le_trans (by linarith only [hn.L] : 48 ≤ log (n:ℝ))
      (le_self_pow₀ (by linarith only [hn.L]) (by decide)))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) e _) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (price.trans b) q.le]

private lemma run {k : ℕ} {r : ℝ} (hn : Tall n) (amp : Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^5 < diam S)
    (rad : (n:ℝ)^(161/100:ℝ) ≤ r) (up : budget n k * r ≤ (n:ℝ)^3)
    (chargeR : Initial.Tri.cost S ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (base : width n ≤ k) (cap : k ≤ stop n+width n)
    (mix : Level S r (min k (stop n))) :
    Reaches (ball S (budget n k * r)) (Tuples n (Shuffle.ramp n)) := by
  have u := width_big hn
  have hr : 1 ≤ r := (one_le_rpow hn.one.le (by norm_num)).trans rad
  have p := zero_lt_one.trans_le hr
  rcases le_or_gt (stop n) k with top|low
  · rw [min_eq_right top] at mix
    have e : (n:ℝ) ≤ r := ((rpow_one _).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))).trans rad
    have rich : Rich S r := le_trans v (volume_le (ball_mono e))
    exact pay_jump hn cap hr up (fun ht => RampJump.stop_jump hn gen hard hr ht mix rich)
  rw [min_eq_left low.le] at mix
  let t := min (k+width n) (stop n)
  have a : k < t := lt_min (by omega) low
  have b : t ≤ stop n := min_le_right _ _
  have c : t ≤ start n := b.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  let T := step n^width n * r
  let R := log (n:ℝ)^15 * Cheap.boost n k * T
  have stepR : r ≤ T := le_mul_of_one_le_left p.le (one_le_pow₀ (step_size hn).1)
  have tp := p.le.trans stepR
  have bound : Cheap.factor n k ≤ log (n:ℝ)^15 * Cheap.boost n k :=
    (Cheap.factor_le hn.toLarge).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide)) Cheap.boost_pos.le)
  have test : Cheap.factor n k * T ≤ R := mul_le_mul_of_nonneg_right bound tp
  have grow : r ≤ R := stepR.trans
    ((le_mul_of_one_le_left tp (Cheap.factor_one hn.toLarge)).trans test)
  have paid : budget n (k+width n) * R ≤ budget n k * r := by
    unfold R T
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (charge hn base) p.le
  have cap' : k+width n ≤ stop n+width n := by omega
  refine Reaches.mono ?_ (ball_mono paid)
  by_cases h : volume S (Cheap.factor n k*T) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · have reach := Initial.on_block_quick hn amp chargeR v far (by omega) mix a.le
      (min_le_left _ _) b
    have lev := Cheap.short hn.toLarge c (hr.trans stepR) reach h
    exact run (k:=k+width n) hn amp gen hard (rad.trans grow) (paid.trans up)
      (chargeR.trans grow) v far (by omega) cap' lev
  have high := (lt_of_not_ge h).trans_le (volume_le (S:=S) (ball_mono test))
  exact pay_jump hn cap' (hr.trans grow) (paid.trans up) (fun ht =>
    RampJump.high_jump hn gen hard (hr.trans grow) ht base low (mix.radius grow) high)
termination_by stop n - k

open Later Initial in
private lemma width_price (hn : Tall n) :
    10*height n + 103000*((stop n:ℝ)-width n+width n) ≤ 11/10^52*log (n:ℝ) := by
  have hp := zero_lt_one.trans_le (height_one n)
  have l := hn.plus
  have h : (stop n:ℝ)*height n ≤ (10000:ℝ)*log (n:ℝ)+2*height n := by
    have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ (10000:ℝ)*log (n:ℝ)/height n)
    rw [stop,Nat.cast_add,Nat.cast_one]
    have q := mul_le_mul_of_nonneg_right x.le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at q
    linarith only [q]
  have z : 10^72 ≤ √(log (n:ℝ)) := by linarith only [hs hn,lowerH hn]
  have y := mul_le_mul (hs hn) z (by norm_num) (sqrt_nonneg _)
  rw [←sq,sq_sqrt l.le] at y
  linarith only [h,y,l,mul_le_mul_of_nonneg_left (lowerH hn)
    (Nat.cast_nonneg (α:=ℝ) (stop n))]

theorem from_width (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^5 < diam S)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S)
    (rad : (n:ℝ)^(161/100:ℝ) ≤ r) (top : r ≤ (n:ℝ)^(21/10:ℝ))
    (chargeR : Initial.Tri.cost S ≤ r) (y : Level S r (Initial.width n)) :
    Babai.Reaches (ball S ((n:ℝ)^(11/10^52:ℝ)*r)) (Tuples n (Shuffle.ramp n)) := by
  have w := Initial.width_top hn
  rw [← min_eq_left w] at y
  have b : budget n (width n) ≤ (n:ℝ)^(11/10^52:ℝ) := by
    unfold budget
    rw [←Real.le_log_iff_exp_le (by have := hn.pos; positivity),log_rpow hn.pos]
    exact width_price hn
  have paid := mul_le_mul_of_nonneg_right b (le_trans (by positivity) rad)
  have up : budget n (width n)*r ≤ (n:ℝ)^3 := by
    apply paid.trans
    apply (mul_le_mul_of_nonneg_left top (by positivity : 0 ≤ (n:ℝ)^(11/10^52:ℝ))).trans
    rw [←rpow_add hn.pos,←rpow_natCast (n:ℝ) 3]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  exact (run hn amp gen hard rad up chargeR v far le_rfl (by omega) y).mono (ball_mono paid)

theorem from_width_le {e : ℝ} (hn : Tall n) (amp : Initial.Ample n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^5 < diam S)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S)
    (rad : (n:ℝ)^(161/100:ℝ) ≤ r) (top : r ≤ (n:ℝ)^(21/10:ℝ))
    (chargeR : Initial.Tri.cost S ≤ r) (y : Level S r (Initial.width n))
    (he : (11/10^52:ℝ) ≤ e) :
    Babai.Reaches (ball S ((n:ℝ)^e*r)) (Tuples n (Shuffle.ramp n)) := by
  apply (from_width hn amp gen hard v far rad top chargeR y).mono
  exact ball_mono (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn.one.le he) (le_trans (by positivity) rad))

end Diameter250.Faster.Independent.FineRampRun
