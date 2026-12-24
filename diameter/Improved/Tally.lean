import Improved.Block
import Improved.FinalJump

/-!
# The cumulative price of renewing the tuple law
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {a b j : ℕ}
open Babai.Alt.Boot

lemma width_big (hn : Tall n) : 2000 ≤ width n := by
  unfold width
  have := root_big hn
  omega

lemma width_top (hn : Tall n) : width n ≤ stop n :=
  (Nat.div_le_self _ _).trans (root_stop hn)

lemma width_bound (hn : Tall n) : √(log (n:ℝ)) ≤ 5*(width n:ℝ) := by
  have a : root n ≤ 5*width n := by
    unfold width
    have := root_big hn
    omega
  exact (Nat.le_ceil _).trans (by exact_mod_cast a)

lemma width_charge (hn : Tall n) :
    10^10*height n*(width n:ℝ) ≤ log (n:ℝ) := by
  have u := mul_le_mul_of_nonneg_right (hs hn) (sqrt_nonneg (log (n:ℝ)))
  rw [←sq,sq_sqrt hn.plus.le] at u
  have v := (Nat.cast_le (α:=ℝ) |>.mpr (show width n ≤ root n from Nat.div_le_self _ _)).trans
    (root_hi hn)
  linarith only [u,mul_le_mul_of_nonneg_left v (zero_le_one.trans (height_one n)),hn.plus]

lemma refresh (hn : Tall n) (base : width n ≤ k) :
    log (log (n:ℝ)^15 * Cheap.boost n k) ≤ 9/10^7 * height n * width n := by
  have l := hn.plus
  have m : 10^9 ≤ (width n:ℝ) := by
    linarith only [width_bound hn,hs hn,lowerH hn]
  have b : (width n:ℝ) ≤ k := Nat.cast_le.mpr base
  have x : 0 < (width n:ℝ) := by linarith only [m]
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) (width_bound hn) 2
  rw [Real.sq_sqrt l.le] at a
  have z : 100*log (n:ℝ)/k ≤ 2500*(width n:ℝ) := by
    rw [div_le_iff₀ (x.trans_le b)]
    linarith only [a,mul_le_mul_of_nonneg_left b x.le]
  rw [Cheap.boost, log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,←ht hn]
  push_cast
  linarith only [z,mul_le_mul_of_nonneg_right (lowerH hn) x.le,
    mul_le_mul_of_nonneg_left m (zero_le_one.trans (height_one n)),x]

def bill (n k : ℕ) :=
  115/100*log (n:ℝ) + 1/10^6*height n*((stop n:ℝ)-k+width n)

lemma floor_bill (top : k ≤ stop n) :
    115/100*log (n:ℝ) ≤ bill n k := by
  have p := zero_lt_one.trans_le (height_one n)
  have y : 0 ≤ (stop n:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr top)
  unfold bill
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg y (by positivity)))

lemma start_bill (hn : Tall n) : bill n (width n) ≤ 117/100*log (n:ℝ) := by
  have hp := zero_lt_one.trans_le (height_one n)
  have l := hn.plus
  have h : (stop n:ℝ)*height n ≤ (10000:ℝ)*log (n:ℝ)+2*height n := by
    have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ (10000:ℝ)*log (n:ℝ)/height n)
    rw [stop,Nat.cast_add,Nat.cast_one]
    have q := mul_le_mul_of_nonneg_right x.le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at q
    linarith only [q]
  have y := hn.logs
  rw [←ht hn] at y
  unfold bill
  linarith only [h,y,l]

lemma charge (hn : Tall n) (base : width n ≤ k) :
    exp (bill n (k+width n)) * (log (n:ℝ)^15 * Cheap.boost n k) * step n^width n ≤
      exp (bill n k) := by
  have p := hn.plus
  have a := zero_lt_one.trans_le (step_size hn).1
  have z : 0 < Cheap.boost n k := exp_pos _
  rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
      log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp,log_pow]
  unfold bill
  rw [Nat.cast_add]
  linarith only [refresh hn base, mul_le_mul_of_nonneg_left (step_size hn).2
    (Nat.cast_nonneg (α:=ℝ) (width n))]

lemma charge_last (hn : Tall n) (top : k ≤ stop n) :
    (n:ℝ)^(11/10:ℝ) * step n^width n ≤ exp (bill n k) := by
  have p := hn.pos
  have a := zero_lt_one.trans_le (step_size hn).1
  rw [←log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_rpow p,log_pow]
  unfold bill
  have z := zero_le_one.trans (height_one n)
  linarith only [hn.plus,mul_le_mul_of_nonneg_left (step_size hn).2
    (Nat.cast_nonneg (α:=ℝ) (width n)),mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr top) z,mul_nonneg z (Nat.cast_nonneg (α:=ℝ) (width n))]

end Diameter250.Initial
