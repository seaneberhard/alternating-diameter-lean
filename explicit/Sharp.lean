import Quantitative.Sweep
import Quantitative.Account
import Quantitative.WidePromotion
import Quantitative.FastStart

/-!
# A numerical exponent for alternating groups

This is a standalone supplement to the alternating-diameter-lean project.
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

theorem ready (hn : Large n) (hl : 10^60 ≤ log (n:ℝ)) :
    Ready rates (10000) n := by
  let K : ℕ := 10000
  have s : 8*((K:ℝ)+10) ≤ log (n:ℝ) :=
    le_trans (by norm_num [K]) hl
  refine ⟨by have := hn.size; omega, s, ?_, ?_⟩
  · rw [mul_comm]
    have t : 2/rates.ζ ≤ log (n:ℝ) := le_trans (by norm_num [rates,eta]) hl
    exact (div_le_iff₀ rates.z0).mp (t.trans ((le_self_pow₀
      (by linarith only [hn.L] : 1 ≤ log (n:ℝ)) (by decide : (4:ℕ) ≠ 0)).trans (Nat.le_ceil _)))
  have d : 8/rates.δ ≤ log (n:ℝ) := le_trans (by norm_num [rates,eta]) hl
  rw [rpow_def_of_pos hn.pos]
  exact le_trans (by linarith only [(div_le_iff₀ rates.d0).mp d]) (add_one_le_exp _)

theorem zone (hn : Large n) (hl : 10^60 ≤ log (n:ℝ)) :
    Joint.Zone n rates.δ (Joint.expense rates.δ) := by
  refine ⟨hn,rates.d0,by norm_num [rates,eta],rfl,?_⟩
  rw [mul_comm, ← div_le_iff₀ (pow_pos (Joint.expense_pos rates.d0) 2)]
  exact le_trans (by norm_num [Joint.expense, rates, eta]) hl

set_option exponentiation.threshold 1000 in
theorem close (hn : Large n) (hl : 10^60 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (lev : Level S r (start n)) (high : (n:ℝ)^rates.δ ≤ volume S r) :
    diam S ≤ (n:ℝ)^(36700:ℝ)*r := by
  have bound : Joint.poolCost rates.δ ≤ 36700 := by
    have h := Scores.high_log (δ:=rates.δ) (by norm_num [rates])
    have l := Scores.low_log rates.d0 (by norm_num [rates])
    unfold Joint.poolCost
    linarith only [pow_le_pow_left₀ (by linarith only [l]) h 2]
  exact (Joint.adaptive 800 (by norm_num [rates]) (zone hn hl)
    (by norm_num [rates]) gen hr lev high).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le bound)
      (zero_le_one.trans hr))

theorem separated (hn : Large n) (hl : 10^60 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (lev : Level S r (start n))
    (hard : (n:ℝ)^rates.finish*r < diam S) : Tight S (36*r) := by
  by_contra bad
  apply hard.not_ge
  have v : 1 ≤ 36*r := by linarith
  have u : r ≤ 36*r := by linarith
  have paid : 36*r ≤ (n:ℝ)*r :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by have := hn.size; omega : 36 ≤ n))
      (zero_le_one.trans hr)
  rcases tight_volume hn gen v (lev.radius u) bad with fast | high
  · apply fast.trans
    apply (mul_le_mul_of_nonneg_left paid (by positivity : 0 ≤ (n:ℝ)^40)).trans
    rw [←mul_assoc,←pow_succ,←Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num [rates])) (zero_le_one.trans hr)
  have t := le_mul_of_one_le_left (zero_le_one.trans v) (one_le_pow₀ (n:=30) hn.one.le)
  apply (close hn hl gen (v.trans t) (lev.radius (u.trans t))
    ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num [rates,eta] : rates.δ ≤ 1/1000)).trans high)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid
    (by positivity : 0 ≤ (n:ℝ)^30)) (by positivity : 0 ≤ (n:ℝ)^(36700:ℝ))).trans
  rw [←mul_assoc ((n:ℝ)^30),←pow_succ,←mul_assoc,←Real.rpow_natCast (n:ℝ) (30+1),←Real.rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num [rates])) (zero_le_one.trans hr)

theorem after_start (hn : Large n) (hh : cutoff ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ R) (level : Level S R (start n)) :
    diam S ≤ (n:ℝ)^(49*10^3:ℝ)*R := by
  have hl := cutoff_low.trans hh
  have g := ready hn hl
  have gate : TunedGates rates S R (10000) := by
    refine ⟨by have := hn.size; omega, g.scale, g.rounding, hr, level, ?_, ?_, ?_⟩
    · intro r h lev high
      exact (close hn hl gen (hr.trans h) lev high).trans (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num [rates])) (zero_le_one.trans (hr.trans h)))
    · intro r h hard
      exact separated hn hl gen (hr.trans h) (level.radius h) hard
    intro r h k hk lev small y m rich sep
    exact promote hn (divisor_room hh) sep g.height g.rounding (by norm_num)
      (zero_le_one.trans (hr.trans h)) hk lev small rich
  have cheap : rates.stepFactor ≤ (n:ℝ)^(1:ℝ) := by
    rw [rpow_one, ← Real.log_le_log_iff (zero_lt_one.trans_le rates.stepFactor_one) hn.pos]
    exact step_log.trans (le_trans (by norm_num) hl)
  apply ((gate.window le_rfl (by linarith only [hn.log])).pay charges hn.pos).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cheap (rpow_pos_of_pos hn.pos rates.finish).le)
    (rpow_pos_of_pos hn.pos _).le) (by positivity)).trans
  rw [←mul_assoc _ _ R,←Real.rpow_add hn.pos,←Real.rpow_add hn.pos,
    ←Real.rpow_natCast (n:ℝ) (10000+10),←Real.rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num [rates,eta])) (zero_le_one.trans hr)



end Babai.Sharp
