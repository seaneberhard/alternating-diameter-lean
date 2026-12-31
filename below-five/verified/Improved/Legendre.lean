import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# A Chebyshev factorial quotient

Legendre's formula for the five factorials gives a nonnegative
contribution at each prime power. At primes p in (n/6,n] its first
term alone is at least one.
-/
open Finset
namespace Diameter250.Cover
variable {n p : ℕ}

lemma mod_thirty (k : ℕ) :
    k/2 + k/3 + k/5 ≤ k + k/30 := by
  have h : k%30/2 + k%30/3 + k%30/5 ≤ k%30 := by
    generalize e : k % 30 = r
    have hr : r < 30 := e ▸ Nat.mod_lt k (by decide)
    interval_cases r <;> decide
  omega

lemma first_term (hp : p.Prime) (n : ℕ) :
    (primorial n).factorization p + ((n/2)/p + (n/3)/p + (n/5)/p) ≤
    (primorial (n/6)).factorization p + (n/p + (n/30)/p) := by
  have c (a) : n/a/p = n/p/a := by rw [Nat.div_div_eq_div_mul,mul_comm,Nat.div_div_eq_div_mul]
  rw [c 2,c 3,c 5,c 30]
  have a := (squarefree_primorial n).natFactorization_le_one p
  have b := mod_thirty (n/p)
  by_cases h : p ≤ n/6
  · have e := hp.factorization_pos_of_dvd (primorial_ne_zero _) (hp.dvd_primorial_iff.mpr h)
    omega
  by_cases h' : p ≤ n
  · have l : 1 ≤ n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
    have u : n/p < 6 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mp (lt_of_not_ge h))
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_primorial_iff.mp h')]
  omega

theorem quotient (n : ℕ) :
    primorial n * ((n/2).factorial * (n/3).factorial * (n/5).factorial) ∣
      primorial (n/6) * (n.factorial * (n/30).factorial) := by
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero (primorial_ne_zero _) (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)))
    (mul_ne_zero (primorial_ne_zero _) (mul_ne_zero (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)))).mp
  intro p
  by_cases hp : p.Prime
  · let B := Nat.log p n + 2
    have u : 1 < B := by unfold B;omega
    have form (a : ℕ) (ha : a ≤ n) :
        a.factorial.factorization p = a/p + ∑ i ∈ Ico 2 B, a/p^i := by
      rw [Nat.factorization_factorial hp ((Nat.log_mono_right ha).trans_lt
        (by unfold B; omega : Nat.log p n < B)),← add_sum_erase _ _
        (mem_Ico.mpr ⟨le_rfl,u⟩),pow_one]
      rw [show (Ico 1 B).erase 1 = Ico 2 B by ext z; simp; omega]
    have part : (∑ i ∈ Ico 2 B, (n/2)/p^i) + (∑ i ∈ Ico 2 B, (n/3)/p^i) +
        (∑ i ∈ Ico 2 B, (n/5)/p^i) ≤ (∑ i ∈ Ico 2 B, n/p^i) + (∑ i ∈ Ico 2 B, (n/30)/p^i) := by
      simp only [← sum_add_distrib]
      refine sum_le_sum (fun i _ => ?_)
      have c (a) : n/a/p^i = n/p^i/a := by rw [Nat.div_div_eq_div_mul,mul_comm,Nat.div_div_eq_div_mul]
      rw [c 2,c 3,c 5,c 30]
      exact mod_thirty _
    simp only [Nat.factorization_mul (primorial_ne_zero _) (mul_ne_zero
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)),
      Nat.factorization_mul (primorial_ne_zero _) (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)),
      Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,form _ (Nat.div_le_self _ _),form n le_rfl]
    linarith only [part,first_term hp n]
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

end Diameter250.Cover
