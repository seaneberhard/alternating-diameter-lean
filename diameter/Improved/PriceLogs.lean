import Improved.ShortPrices

/-!
# Absorbing the loss for short roots

At every level used by the iteration, even the first one, the
logarithm of the loss is small compared to the volume increase.
-/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Code
variable {n N k a : ℕ} {w : A n} {S : Finset (A n)} {r : ℝ}

lemma start_pos (hn : Room n) (hk : start n ≤ k) : 1 ≤ k := by
  have h : (1:ℝ) ≤ (k:ℝ) := (one_le_pow₀ (by linarith only [hn.long] :
    1 ≤ log (n:ℝ))).trans ((start_sq _).trans (Nat.cast_le.mpr hk))
  exact_mod_cast h

lemma root_error (hn : Room n) (hk : start n ≤ k) :
    2 * log (rootFactor n:ℝ) ≤ k * log (n:ℝ)/1000 := by
  have l := hn.plus
  have b : (⌈6*log (n:ℝ)⌉₊:ℝ) ≤ 7*log (n:ℝ) := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log (n:ℝ)),hn.long]
  unfold rootFactor
  push_cast
  rw [log_pow,log_pow]
  push_cast
  have d := (start_sq n).trans (Nat.cast_le.mpr hk)
  nlinarith only [mul_le_mul_of_nonneg_right b l.le,
    mul_le_mul_of_nonneg_left (show 28000 ≤ log (n:ℝ) by linarith only [hn.long])
      (Nat.cast_nonneg (α:=ℝ) k),d]

lemma large_size {m : ℕ} {a : ℝ} (hn : Room n)
    (hk : start n ≤ k) (hkn : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ))
    (hm : √(n:ℝ) ≤ (m:ℝ)) (h : (m.descFactorial k:ℝ) ≤ 2 * (rootFactor n:ℝ)^2 * exp (2*a)) :
    k * log (n:ℝ) / 5 ≤ a := by
  have hn' := hn.pos
  have hn0 : 0 < (n:ℝ) := by positivity
  have h2 : 2 ≤ (n:ℝ)^(1/4:ℝ) := by
    rw [← Real.log_le_log_iff (by norm_num) (by positivity), Real.log_rpow hn0]
    linarith only [hn.long,log_two_le]
  have hm' : 2 * k ≤ √(n:ℝ) := by
    rw [Real.sqrt_eq_rpow,show (1/2:ℝ) = 1/4 + 1/4 by norm_num,Real.rpow_add hn0]
    exact mul_le_mul h2 hkn (by positivity) (by positivity)
  have he : (m:ℝ) ≤ ((m+1-k:ℕ):ℝ) + k := by exact_mod_cast (by omega : m ≤ m+1-k+k)
  have hm0 : √(n:ℝ)/2 ≤ ((m+1-k:ℕ):ℝ) := by linarith
  have hd : (√(n:ℝ)/2)^k ≤ (m.descFactorial k:ℝ) :=
    (pow_le_pow_left₀ (by positivity) hm0 _).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial m k)
  have rp : 0 < (rootFactor n:ℝ) := by unfold rootFactor; push_cast; positivity
  have hb := Real.log_le_log (by positivity) (hd.trans h)
  rw [Real.log_pow,Real.log_div (by positivity) (by norm_num),Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_exp] at hb
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast start_pos hn hk
  push_cast at hb
  nlinarith only [hb,root_error hn hk,hk1,log_two_le,
    mul_le_mul_of_nonneg_right (by linarith only [hn.long] : 100 ≤ log (n:ℝ)) (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) k)]


theorem Prepared.increase (pr : Prepared S r w N) (h : Priced S w r)
    (ha : 0 < a) (ha' : a ≤ N) (hm : √(n:ℝ) ≤ ((fixed (w^a)).card:ℝ))
    (hk : start n ≤ k) (hkn : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) (lev : Level S r k) :
    volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r) := by
  have h := large_size pr.room hk hkn hm (pr.tuples h ha ha' (start_pos pr.room hk) lev)
  linarith only [h]

theorem Prepared.images {t : ℕ} (pr : Prepared S (2*r) w N) (h : Priced S w (2*r))
    (ha : 0 < a) (ha' : a ≤ N) (hk : start n ≤ k)
    (inc : volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r)) (T : Fin t → Fin n) :
    ((listImages S (2*r) T (colour w a)).card:ℝ) ≤
       2*exp (201/100*(volume S (36*r) - volume S r)) := by
  apply (pr.count T h ha ha' (D:=listImages S (2*r) T (colour w a))
    (Finset.filter_subset _ _) (fun y hy => ?_)).trans
  · have hr := pr.pos
    have h0 := pr.room.pos
    have rp : 0 < (rootFactor n:ℝ) := by unfold rootFactor; push_cast; positivity
    rw [show 18*(2*r) = 36*r by ring,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_exp,log_exp]
    push_cast
    linarith only [root_error pr.room hk,inc,volume_le
      (ball_mono (S:=S) (show 18*r ≤ 36*r by linarith)),volume_le
      (ball_mono (S:=S) (show r ≤ 2*r by linarith)),mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) pr.room.plus.le]
  exact funext fun i => mem_fixed.mp (colour_fixed (dvd_refl a) ((Finset.mem_filter.mp hy).2 i))

end Diameter250.Code
