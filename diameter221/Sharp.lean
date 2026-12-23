import Quantitative.Account
import Quantitative.WidePromotion

/-!
# Parameters and costs for the middle range

We use the fixed-point threshold n^(895/1000), a position-dependent entropy estimate,
and separate prices for volume growth and for increasing the tuple level. No new hypotheses are added.
-/

open Real Vtlean.NonVN Vtlean.FiniteSimple
noncomputable section

namespace Babai.Sharp
open Alt Decoder

/-! ## Parameters for increasing the tuple level -/

def eta : ℝ := 67 / 10^8
def gammaRate : ℝ := 565 / 10^5
def theta : ℝ := 24 / 10^4

def rates : Parameters where
  C := 103*10^7
  c := 1 / (515*10^7)
  ζ := eta/5
  δ := 1/10^7
  setup := 0
  finish := 36800
  C1 := by norm_num
  c0 := by norm_num
  z0 := by norm_num [eta]
  d0 := by norm_num [eta]
  d1 := by norm_num [eta]

theorem limits : Tuned eta gammaRate theta (12/1000) (67/10^6) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,⟨374,?_,?_,?_,?_⟩,⟨374,?_,?_,?_,?_⟩⟩
  all_goals norm_num [eta, gammaRate, theta, Tails.momentPower,Tails.edge]

theorem prices : Plan rates eta theta := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · norm_num [rates,samples,theta]
  · norm_num [rates,samples,theta,eta,Rates.widthRate]
  · norm_num [eta]
  · have e := Nat.ceil_lt_add_one (show 0 ≤ 44/eta by norm_num [eta])
    exact le_trans (mul_le_mul_of_nonneg_left e.le (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num [rates,eta])
  · norm_num [rates,eta]
  · rfl

theorem promote : TunedPromotes rates eta := tuned_promotes limits prices

theorem step_log : log rates.stepFactor ≤ 30 := by
  have hi : rates.stepFactor ≤ (2:ℝ)^30 := by norm_num [Parameters.stepFactor, rates, max_def]
  apply (Real.log_le_log (zero_lt_one.trans_le rates.stepFactor_one) hi).trans
  rw [Real.log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem charges : Charges rates (2061*10^7) (45*10^7) := by
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · norm_num [Parameters.gain, rates, eta, min_def]
  · norm_num [rates,eta]
  exact (Real.log_le_log (zero_lt_one.trans_le rates.C1)
    (show rates.C ≤ rates.stepFactor from le_max_right _ _)).trans step_log

/-! ## Charging the transitions and the terminal argument -/

variable {n : ℕ} {S : Finset (A n)} {R r : ℝ}

def cutoff : ℝ := max (10^60) (exp (10^8))

lemma cutoff_low : 10^60 ≤ cutoff := le_max_left _ _

lemma divisor_room (hl : cutoff ≤ log (n:ℝ)) :
    ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ eta/10*(j:ℝ) := by
  let j : ℕ := 10^8
  refine ⟨j,?_,by norm_num [eta,j]⟩
  apply le_trans _ ((show exp (10^8:ℝ) ≤ cutoff from le_max_right _ _).trans hl)
  rw [show (10:ℝ)^8 = (j:ℝ)*1 by norm_num [j],exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num)
    (by linarith only [Real.add_one_le_exp (1:ℝ)]) _

end Babai.Sharp
