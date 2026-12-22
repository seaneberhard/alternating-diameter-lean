import Reduction.Laws

open Real Vtlean.NonVN
namespace Babai.Alt.Opening

theorem square_size {n : ℕ} {S : Finset (A n)} {a b c : ℝ}
    (hn : 1 < (n : ℝ)) (h : a ≤ c*b^2)
    (growth : c*(log ((n : ℝ)^b))^2 ≤ volume S ((n : ℝ)^b)) :
    a*(log (n : ℝ))^2 ≤ volume S ((n : ℝ)^b) := by
  rw [log_rpow (zero_lt_one.trans hn), mul_pow, ← mul_assoc] at growth
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans growth

theorem choose_power {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c) :
    ∃ b : ℝ, 0 ≤ b ∧ a ≤ c*b^2 := by
  refine ⟨√(a/c), sqrt_nonneg _, ?_⟩
  rw [sq_sqrt (div_nonneg (zero_le_one.trans ha) hc.le), mul_div_cancel₀ _ hc.ne']

end Babai.Alt.Opening
