import Improved.Primes

/-!
# Shorter batches
-/

open Real
namespace Diameter250.Cover
variable {n p : ℕ}

lemma log_precise (h : 10^10 ≤ n) : log (primorial (30*n):ℝ) ≤ 347/10*n := by
  have np : 1 ≤ n := by omega
  have nr : 10^10 ≤ (n:ℝ) := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by positivity
  have a := (prices_at np 15 (by decide)).1
  have b := (prices_at np 10 (by decide)).1
  have c := (prices_at np 6 (by decide)).1
  have d := (prices_at np 30 (by decide)).2
  have e := (factorial_prices np).2
  have f := prime_log (5*n)
  push_cast at a b c d f
  rw [show (15:ℝ)=3*5 by norm_num,log_mul (by norm_num) (by norm_num)] at a
  rw [show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)] at b
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)] at c
  rw [show (30:ℝ)=2*(3*5) by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)] at d
  have three := Real.log_le_log (by norm_num) (show (3:ℝ)^29 ≤ 2^46 by norm_num)
  have five := Real.log_le_log (by norm_num) (show (5:ℝ)^3 ≤ 2^7 by norm_num)
  rw [log_pow,log_pow] at three five
  push_cast at three five
  have cost : log (n:ℝ) ≤ (n:ℝ)/1000 := by
    have s := Real.log_le_rpow_div p.le (by norm_num : (0:ℝ) < 1/2)
    rw [←sqrt_eq_rpow] at s
    nlinarith only [s,sq_sqrt p.le,nr,show 100000 ≤ √(n:ℝ) from
      le_sqrt_of_sq_le (by linarith only [nr])]
  linarith only [a,b,c,d,e,f,factorial_sum n,three,five,Real.log_two_lt_d9,cost,nr,
    mul_le_mul_of_nonneg_left three p.le,mul_le_mul_of_nonneg_left five p.le,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le p.le]

lemma log_primorial (h : 10^13 ≤ p) : log (primorial p:ℝ) ≤ 116/100*p := by
  let n := p/30+1
  have le : p ≤ 30*n := by unfold n;omega
  have top : 30*(n:ℝ) ≤ p+30 := by exact_mod_cast (show 30*n ≤ p+30 by unfold n;omega)
  apply (Real.log_le_log (Nat.cast_pos.mpr (primorial_pos p))
    (Nat.cast_le.mpr (primorial_mono le))).trans
  exact (log_precise (show 10^10 ≤ n by unfold n;omega)).trans (by
    linarith only [top,show 10^13 ≤ (p:ℝ) by exact_mod_cast h])

def fee (A : ℕ) := 84*A/100+10^14

lemma fee_twice (a : ℕ) : fee (2*a) ≤ 2*fee a := by unfold fee;omega
lemma fee_positive (a : ℕ) : 0 < fee a := by unfold fee;omega

lemma below_fee {A j : ℕ} (hp : 0 < p) (h : (4^fee A)^j ≤ primorial p) :
    j*A < p := by
  by_cases e : 10^13 ≤ p
  · have a : (84:ℝ)*A ≤ 100*fee A :=
      by exact_mod_cast (show 84*A ≤ 100*fee A by unfold fee;omega)
    have c := Real.log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr h)
    push_cast at c
    rw [log_pow,log_pow,show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at c
    have b : (1161:ℝ)/1000 * (j*A:ℕ) ≤ log (primorial p:ℝ) := by
      push_cast
      linarith only [c,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) j),
        mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity : (0:ℝ) ≤ j*(fee A:ℝ)),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) A)]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [b,log_primorial e,Nat.cast_pos (α:=ℝ) |>.mpr hp]
  have v := h.trans_lt (primorial_lt_four_pow p hp.ne')
  rw [←pow_mul,Nat.pow_lt_pow_iff_right (by decide : 1 < (4:ℕ))] at v
  by_cases q : j = 0
  · simpa [q] using hp
  have w := Nat.le_mul_of_pos_right (fee A) (Nat.pos_of_ne_zero q)
  unfold fee at w v
  omega

end Diameter250.Cover
