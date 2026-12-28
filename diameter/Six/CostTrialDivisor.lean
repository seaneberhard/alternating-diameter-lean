import Improved.Scale
import Quantitative.Divisors
import Mathlib.NumberTheory.Divisors

/-!
Uniform divisor bound for the prediction sums, paper.tex lines 3045–3056.
Use the existing divisor moment bound with k = 3,000,000.
-/
namespace Six.CostTrialDivisor

open Real Filter Diameter250 Babai.Alt.Decoder

theorem eventually_divisors :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d ≤ n →
      (d.divisors.card : ℝ) ≤ (n:ℝ)^(0.000001:ℝ) := by
  filter_upwards [eventually_log ((2 : ℝ)^3000000)] with n hn
  intro d hd
  rcases d.eq_zero_or_pos with h | h
  · subst d
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity
  have he : d.divisors = Factors.divisors d := by
    ext i
    rw [Nat.mem_divisors, Factors.mem h]
    exact and_iff_left h.ne'
  rw [he]
  exact Factors.divisor_bound h hd hn (by norm_num)

end Six.CostTrialDivisor
