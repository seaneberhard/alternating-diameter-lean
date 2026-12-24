import Quantitative.Account
import Improved.Promotion

/-!
# Choosing the parameters of the middle range

A volume of 36000 k log n suffices to attempt a promotion. A successful
promotion may use a factor of 10^8 in radius. We charge these constants
in different terms of the potential.
-/

noncomputable section
open Real Vtlean.NonVN Vtlean.FiniteSimple
namespace Babai.Sharp
open Alt Diameter250.Split

def rates : Parameters where
  C := 36000
  run := 10^8
  c := 1/185000
  ζ := advance/(401/100)
  δ := reachExponent
  setup := 0
  finish := 15
  C1 := by norm_num
  run1 := by norm_num
  c0 := by norm_num
  z0 := by norm_num [advance]
  d0 := by norm_num [reachExponent]
  d1 := by norm_num [reachExponent]

theorem step_log : log rates.run ≤ 185/10 := by
  change log ((10:ℝ)^8) ≤ 185/10
  rw [Real.log_pow,show (10:ℝ)=2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
  push_cast
  linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]

variable {n : ℕ}

def cutoff : ℝ := max (10^60) (exp (10^8))

lemma divisor_room (hl : cutoff ≤ log (n:ℝ)) :
    ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ stride/10*(j:ℝ) := by
  let j : ℕ := 10^8
  refine ⟨j,?_,by norm_num [stride,j]⟩
  apply le_trans _ ((show exp (10^8:ℝ) ≤ cutoff from le_max_right _ _).trans hl)
  rw [show (10:ℝ)^8 = (j:ℝ)*1 by norm_num [j],exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num)
    (by linarith only [Real.add_one_le_exp (1:ℝ)]) _

end Babai.Sharp
