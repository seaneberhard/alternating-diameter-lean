import Improved.Tally

/-!
# Advance to the smoothing threshold and finish the initial law
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
open Babai.Alt.Boot

lemma on_block (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^8 ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (low : 6 ≤ k) (mix : Level S r k)
    (kt : k ≤ t) (near : t ≤ k+width n) (top : t ≤ stop n) :
    Reaches (ball S (step n^width n*r)) (Tuples n t) := by
  have h := block hn amp rad v far low mix (by omega : t-k ≤ width n) (by omega)
  rw [Nat.add_sub_of_le kt] at h
  exact h.mono (ball_mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (step_size hn).1 (by omega)) (le_trans (by positivity) rad)))

lemma run {k : ℕ} {r : ℝ} (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^8 ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (base : width n ≤ k) (cap : k ≤ stop n+width n)
    (mix : Level S r (min k (stop n))) :
    Level S (exp (bill n k)*r) (start n) := by
  have u := width_big hn
  have hr : 1 ≤ r := (one_le_pow₀ hn.one.le).trans rad
  have p := zero_lt_one.trans_le hr
  rcases le_or_gt (stop n) k with top|low
  · rw [min_eq_right top] at mix
    have e : (n:ℝ) ≤ r := (le_self_pow₀ hn.one.le (by decide)).trans rad
    have rich : Rich S r := le_trans v (volume_le (ball_mono e))
    apply (Later.finish hn hr rich mix).radius
    apply mul_le_mul_of_nonneg_right _ p.le
    rw [←log_le_iff_le_exp (by have := hn.pos;positivity),log_pow]
    push_cast
    have z : 0 ≤ (stop n:ℝ) - k + width n := by
      have y := Nat.cast_le (α:=ℝ) |>.mpr cap
      rw [Nat.cast_add] at y
      linarith only [y]
    unfold bill
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
      (zero_le_one.trans (height_one n))) z)
  rw [min_eq_left low.le] at mix
  let t := min (k+width n) (stop n)
  have a : k < t := lt_min (by omega) low
  have b : t ≤ stop n := min_le_right _ _
  have c : t ≤ start n := b.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have stepR := le_mul_of_one_le_left p.le (one_le_pow₀ (step_size hn).1 (n:=width n))
  have reach := on_block hn amp rad v far (by omega) mix a.le (min_le_left _ _) b
  rcases Boot.cheap_law hn.toLarge (u.trans base) (hr.trans stepR) (mix.radius stepR) a c reach
    with done|lev
  · rw [←mul_assoc] at done
    exact done.radius (mul_le_mul_of_nonneg_right (charge_last hn low.le) p.le)
  have bound : 1 ≤ log (n:ℝ)^15 * Cheap.boost n k := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [hn.L])) (Cheap.boost_one hn.toLarge)
  have r' := (rad.trans stepR).trans (le_mul_of_one_le_left (le_trans p.le stepR) bound)
  have res := run (k:=k+width n) hn amp r' v far (by omega) (by omega) lev
  rw [←mul_assoc,←mul_assoc] at res
  exact res.radius (mul_le_mul_of_nonneg_right (charge hn base) p.le)
termination_by stop n - k

lemma first_block (hn : Tall n) (amp : Ample n)
    (v : Rich S (n:ℝ)) (far : Far S) (mix : Level S ((n:ℝ)^8) 6) :
    Level S ((n:ℝ)^(91/10:ℝ)) (width n) := by
  have l := width_big hn
  have w := width_top hn
  have h := on_block hn amp le_rfl v far (by decide) mix (by omega : 6 ≤ width n)
    (by omega) w
  have u := w.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have p := hn.pos
  let R := step n^width n*(n:ℝ)^8
  have e := zero_lt_one.trans_le (step_size hn).1
  have z : 0 < R := by unfold R;positivity
  have t : 0 < (width n:ℝ) := Nat.cast_pos.mpr (by omega)
  have reach : Reaches (ball S (12*(width n:ℝ)^2*(2*R+2*R))) (Tuples n (width n)) := by
    apply h.mono
    apply ball_mono
    change R ≤ _
    nlinarith only [z,mul_le_mul_of_nonneg_right (one_le_pow₀
      (Nat.one_le_cast.mpr (by omega : 1 ≤ width n)) (n:=2)) z.le]
  apply (law_of_transport (hn.toLarge.room u) (by positivity) reach).radius
  apply (transport_price hn.toRoom (by omega) z.le (cap_of_start hn.toRoom u)).trans
  unfold R
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow p,log_mul (by positivity) (by positivity),log_pow,log_pow,log_rpow p]
  push_cast
  linarith only [width_charge hn,mul_le_mul_of_nonneg_left (step_size hn).2
    (Nat.cast_nonneg (α:=ℝ) (width n)),hn.plus]

end Diameter250.Initial
