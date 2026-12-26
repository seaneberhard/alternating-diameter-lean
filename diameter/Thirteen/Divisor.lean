import Improved.Scale
import Quantitative.WidePromotion

/-! The divisor and period bounds for the two prediction tests. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
namespace Diameter250.XIII

variable {n d : ℕ}

theorem divisor13 (h : (2:ℝ)^30000 ≤ log (n:ℝ)) (hd : 0 < d) (top : d ≤ n) :
    Factors.count d ≤ (n:ℝ)^(1/10000:ℝ) :=
  Factors.divisor_bound hd top h (by norm_num)

theorem peak13 (hn : Room n) (g : A n) :
    ∃ d, Peak g d ∧ (n:ℝ)^(499/1000:ℝ) ≤ (colour g d).card := by
  obtain ⟨d,p⟩ := peak_exists g (by have := hn.size; omega)
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have a : 10000 ≤ log (n:ℝ)^9 := hn.L.trans (le_self_pow₀ m (by decide))
  have b : 1 + log (n:ℝ) ≤ log (n:ℝ)^10 := by
    linarith only [m,mul_le_mul_of_nonneg_right a hn.plus.le]
  exact ⟨d,p,broad_peak p b
    (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))⟩

end Diameter250.XIII
end
