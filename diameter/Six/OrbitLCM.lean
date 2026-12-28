import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
Common multiples of prescribed cycle lengths, for paper.tex lines 505 and 610–615.
The full binomial estimate is already in Mathlib. To retain only the odd lengths,
restore one power of two, bounded by the largest length under consideration.
-/

namespace Six.OrbitLCM

variable {n s N : ℕ}

theorem lcmUpto_dvd_of_dvd (hdvd : ∀ j : ℕ, 0 < j → j ≤ s → j ∣ N) :
    Nat.lcmUpto s ∣ N := by
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
  exact hdvd j h₁ h₂

/-- The full estimate for the small blocks in the cycle exchange (line 505). -/
theorem pow_le_of_dvd (hN : 0 < N) (hdvd : ∀ j : ℕ, 0 < j → j ≤ s → j ∣ N) :
    2 ^ s ≤ (s + 1) * N :=
  (Chebyshev.two_pow_le_mul_lcmUpto s).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hN (lcmUpto_dvd_of_dvd hdvd)))

theorem lcmUpto_le_of_odd_dvd (hs : 0 < s) (hN : 0 < N)
    (hdvd : ∀ j : ℕ, Odd j → j ≤ s → j ∣ N) :
    Nat.lcmUpto s ≤ s * N := by
  refine le_trans (b := 2 ^ Nat.log 2 s * N) ?_
    (Nat.mul_le_mul_right N (Nat.pow_log_le_self 2 hs.ne'))
  apply Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) hN)
  apply lcmUpto_dvd_of_dvd
  intro j hj hjs
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hk : 2 ^ k ≤ s := (Nat.le_of_dvd hj (dvd_mul_right _ _)).trans hjs
  have hms : m ≤ s := (Nat.le_of_dvd hj (dvd_mul_left _ _)).trans hjs
  exact mul_dvd_mul (pow_dvd_pow 2 (Nat.le_log_of_pow_le (by decide) hk)) (hdvd m hm hms)

/-- The odd path bound of line 615, valid for every positive cutoff. -/
theorem pow_le_of_odd_dvd (hs : 0 < s) (hN : 0 < N)
    (hdvd : ∀ j : ℕ, Odd j → j ≤ s → j ∣ N) :
    2 ^ s ≤ s * (s + 1) * N := by
  rw [mul_comm s (s + 1), mul_assoc]
  exact (Chebyshev.two_pow_le_mul_lcmUpto s).trans
    (Nat.mul_le_mul_left _ (lcmUpto_le_of_odd_dvd hs hN hdvd))

private theorem sq_lt_pow (hs : 7 ≤ s) : s ^ 2 < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

/-- The logarithmic cutoff in line 615 already forces order above the cube
for every degree at least eight. For this step we use the stronger estimate
for the full least common multiple that holds from seven onwards. -/
theorem cube_lt_of_odd_dvd (hn : 8 ≤ n) (hs : 10 * Real.log n ≤ s) (hN : 0 < N)
    (hdvd : ∀ j : ℕ, Odd j → j ≤ s → j ∣ N) :
    n ^ 3 < N := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₇ : 7 ≤ s := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3)
      (show (2 : ℝ) ^ 3 ≤ n by exact_mod_cast hn)
    rw [Real.log_pow] at h
    norm_num at h
    have : (7 : ℝ) ≤ s := by linarith [Real.log_two_gt_d9]
    exact_mod_cast this
  have h₆ : (n ^ 3) ^ 2 < 2 ^ s := by
    suffices (n : ℝ) ^ 6 < 2 ^ s by
      rw [← pow_mul]
      exact_mod_cast this
    apply (Real.log_lt_log_iff (pow_pos hn₀ _) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    norm_num
    have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    linarith [mul_lt_mul_of_pos_left Real.log_two_gt_d9 hs₀]
  have hpow : 2 ^ s ≤ s * N :=
    (Chebyshev.two_pow_le_lcmUpto h₇).trans (lcmUpto_le_of_odd_dvd (by omega) hN hdvd)
  by_contra! h
  have hle := hpow.trans (Nat.mul_le_mul_left s h)
  rcases le_total s (n ^ 3) with hsmall | hlarge
  · rw [sq] at h₆
    exact h₆.not_ge (hle.trans (Nat.mul_le_mul_right _ hsmall))
  · have hsq := sq_lt_pow h₇
    rw [sq] at hsq
    exact hsq.not_ge (hle.trans (Nat.mul_le_mul_left _ hlarge))

end Six.OrbitLCM
