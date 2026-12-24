import Quantitative.Account
import Improved.Promotion

/-!
# Two numerical estimates for the intermediate levels
-/

noncomputable section
open Real Vtlean.NonVN Vtlean.FiniteSimple
namespace Babai.Sharp
open Alt Diameter250.Split

theorem step_log : log 18 ≤ 2895/1000 := by
  rw [show (18:ℝ) = 2*3^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
  push_cast
  linarith only [Real.log_two_lt_d9,Real.log_three_lt_d9]

variable {n : ℕ}

def cutoff : ℝ := max (10^60) (exp (10^8))

lemma divisor_room (z : ScalePoint) (hl : cutoff ≤ log (n:ℝ)) :
    ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ stride z/10*(j:ℝ) := by
  let j : ℕ := 10^8
  refine ⟨j,?_,by unfold stride j;push_cast;linarith only [z.lo]⟩
  apply le_trans _ ((show exp (10^8:ℝ) ≤ cutoff from le_max_right _ _).trans hl)
  rw [show (10:ℝ)^8 = (j:ℝ)*1 by norm_num [j],exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num)
    (by linarith only [Real.add_one_le_exp (1:ℝ)]) _

end Babai.Sharp
