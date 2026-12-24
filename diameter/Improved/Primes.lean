import Improved.Legendre
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# An upper bound for the product of primes

The factorial quotient saves enough on the lengths of the batches
to pay for removing the divisors of almost all cycle lengths.
-/

open Real
namespace Diameter250.Cover
variable {n m : ℕ}

lemma factorial_prices (h : 1 ≤ n) :
    n * log n - n + 1 ≤ log (n.factorial:ℝ) ∧
    log (n.factorial:ℝ) ≤ n * log n - n + 1 + log n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have p : 0 < (n:ℝ) := Nat.cast_pos.mpr h
    have q := Nat.factorial_pos n
    have low : 1 ≤ ((n:ℝ)+1)*(log (n+1:ℝ)-log (n:ℝ)) := by
      have a := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (n+1:ℝ)/n)
      rw [inv_div,log_div (by positivity) p.ne'] at a
      field_simp at a
      linarith only [a]
    have high : (n:ℝ)*(log (n+1:ℝ)-log (n:ℝ)) ≤ 1 := by
      have a := Real.log_le_sub_one_of_pos (by positivity : 0 < (n+1:ℝ)/n)
      rw [log_div (by positivity) p.ne'] at a
      field_simp at a
      linarith only [a]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) (by positivity)]
    constructor <;> linarith only [low,high,ih.1,ih.2]

lemma prices_at (h : 1 ≤ n) (a : ℕ) (ha : 1 ≤ a) :
    (a:ℝ)*n*(log a + log n) - a*n + 1 ≤ log ((a*n).factorial:ℝ) ∧
    log ((a*n).factorial:ℝ) ≤ (a:ℝ)*n*(log a + log n) - a*n + 1 + (log a + log n) := by
  have t := factorial_prices (Nat.mul_pos ha h)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at t
  exact t

lemma prime_log (m : ℕ) : log (primorial m:ℝ) ≤ m*(2*log 2) := by
  have h := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos m))
    (Nat.cast_le (α:=ℝ) |>.mpr (primorial_le_four_pow m))
  push_cast at h
  rw [log_pow,show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num),←two_mul] at h
  exact h

lemma factorial_sum (n : ℕ) :
    log (primorial (30*n):ℝ) + (log ((15*n).factorial:ℝ) + log ((10*n).factorial:ℝ) +
      log ((6*n).factorial:ℝ)) ≤
    log (primorial (5*n):ℝ) + (log ((30*n).factorial:ℝ) + log (n.factorial:ℝ)) := by
  have d := quotient (30*n)
  rw [show 30*n/2 = 15*n by omega,show 30*n/3 = 10*n by omega,
    show 30*n/5 = 6*n by omega,show 30*n/6 = 5*n by omega,Nat.mul_div_cancel_left _ (by decide : 0 < 30)] at d
  have p := primorial_pos (30*n)
  have q := primorial_pos (5*n)
  have y := Nat.le_of_dvd (Nat.mul_pos q (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))) d
  have a := Real.log_le_log (Nat.cast_pos.mpr
    (Nat.mul_pos p (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)))) (Nat.cast_le (α:=ℝ) |>.mpr y)
  have h1 := Nat.factorial_pos (15*n)
  have h2 := Nat.factorial_pos (10*n)
  have h3 := Nat.factorial_pos (6*n)
  have h4 := Nat.factorial_pos (30*n)
  have h5 := Nat.factorial_pos n
  simp only [Nat.cast_mul] at a
  repeat rw [log_mul (by positivity) (by positivity)] at a
  exact a

end Diameter250.Cover
