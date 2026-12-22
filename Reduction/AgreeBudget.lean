import Reduction.AgreeBase

/-! Count the m quotient records and a single agreement family per record. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails
variable {n m : ℕ} {θ : ℝ}

theorem score_budget {E κ : ℝ} (hn : 1 ≤ n) (hE : 0 ≤ E) (ht : 0 ≤ θ)
    (hm : θ*(m+1:ℝ) ≤ κ/8) (l : log (n:ℝ) ≤ θ*E) :
    (exp ((1+θ)*E))^m * exp ((1-κ)*E) * (n:ℝ) ≤ cutoff θ E ^ (m+1) := by
  unfold cutoff
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,log_exp,log_pow,log_exp]
  push_cast
  have nonneg := mul_nonneg (mul_nonneg ht (by positivity : 0 ≤ (m:ℝ)+1)) hE
  linarith only [nonneg, mul_le_mul_of_nonneg_right hm hE,l]

end Babai.Alt.Agreement
end
