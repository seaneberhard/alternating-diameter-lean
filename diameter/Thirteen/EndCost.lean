import Improved.FastEnd

open Real Filter

namespace Diameter250.XIII

theorem end_big : ∀ᶠ n : ℕ in atTop, EndCost n (89/10000) (528/100) := by
  have h : log (1 / (89/10000 : ℝ)) ≤ 473/100 := by
    rw [show 1 / (89/10000 : ℝ) = (100/89 : ℝ) * 10^2 by norm_num]
    exact (log_decimal 2 (by norm_num : (0 : ℝ) < 100/89)).trans (by norm_num)
  exact Fast.end_cost (a := 89/10000) (b := 953/100) (p := 528/100)
    (by norm_num) (by linarith only [h]) (by norm_num) (by norm_num)

theorem end_mid : ∀ᶠ n : ℕ in atTop, EndCost n (999/1000000) (748/100) := by
  have h : log (1 / (999/1000000 : ℝ)) ≤ 6911/1000 := by
    rw [show 1 / (999/1000000 : ℝ) = (1000/999 : ℝ) * 10^3 by norm_num]
    exact (log_decimal 3 (by norm_num : (0 : ℝ) < 1000/999)).trans (by norm_num)
  exact Fast.end_cost (a := 999/1000000) (b := 1393/100) (p := 748/100)
    (by norm_num) (by linarith only [h]) (by norm_num) (by norm_num)

end Diameter250.XIII
