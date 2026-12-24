import Improved.Reassemble
import Quantitative.WidePromotion

/-!
# Scales for the two tests

The exponent of the saving on each layer is independent of the
fractional increase in the length. The costs of counting patterns and
projecting rows come from a third, much smaller parameter.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Rates
variable {d h f : ℕ}


def tick : ℝ := 85/10^8
def stride : ℝ := 16/10^6
def advance : ℝ := 140/10^6
def dampen : ℝ := 2/10^6
def splitCut : ℝ := 2219/10^6
def thinCut : ℝ := 2218/10^6
def wideCut : ℝ := 2220/10^6
def thinLimit : ℝ := 44/10^4
def thinDecay : ℝ := 159/10^6
def wideDecay : ℝ := 774/10^5
def thinDebit : ℝ := 7/10^4
def wideDebit : ℝ := 6/100

lemma thin_ladder : Tails.Ladder 1279 thinDebit thinLimit thinDecay := by
  constructor <;> norm_num [thinLimit,thinDecay,thinDebit,Tails.momentPower,Tails.edge]

lemma wide_ladder : Tails.Ladder 14 wideDebit (245/1000) wideDecay := by
  constructor <;> norm_num [wideDecay,wideDebit,Tails.momentPower,Tails.edge]

variable (cfg : WideSetup n k q stride) (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick)

include cfg

lemma five : k ≤ 5*q := by have := cfg.hi;have := cfg.bottom;omega

lemma length_pos : 1 ≤ q := by have := five cfg;have := cfg.pos;omega

lemma four : 4 ≤ (n:ℝ)^(stride*q) := by
  have h := cfg.excess (show 0 ≤ k by omega)
  norm_num at h
  linarith only [h]

include tiny

lemma low_cost {j : ℕ} (cut : j ≤ 10*q) : (8*(k:ℝ))^j ≤ (n:ℝ)^(stride*q) := by
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  refine (pow_le_pow_left₀ (by positivity) tiny j).trans ?_
  rw [←rpow_mul_natCast pos.le]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  unfold tick stride
  linarith only [show (j:ℝ) ≤ 10*q by exact_mod_cast cut,Nat.cast_nonneg (α:=ℝ) q]

lemma count_shapes : countShapes q ≤ (n:ℝ)^(stride*q) := by
  have := cfg.lo
  have y := length_pos cfg
  have b : 8*(q:ℝ) ≤ 8*k := by exact_mod_cast (by omega : 8*q ≤ 8*k)
  exact (count_price (le_refl q) b cfg.base_size).trans (low_cost cfg tiny (by omega))

lemma count_patterns (hh : h ≤ 2*q) : patternLoss h ≤ (n:ℝ)^(stride*q) := by
  have := cfg.lo
  have y := length_pos cfg
  have b : 8*(h:ℝ) ≤ 8*k := by exact_mod_cast (by omega : 8*h ≤ 8*k)
  exact (pattern_price (le_refl h) b cfg.base_size).trans (low_cost cfg tiny (by omega))

lemma projection_price : rowCost q ≤ (n:ℝ)^(tick*q) := by
  rw [rowCost,←mul_pow,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have := cfg.lo
  exact pow_le_pow_left₀ (by positivity) ((show 2*(q:ℝ) ≤ 8*k by
    exact_mod_cast (by omega : 2*q ≤ 8*k)).trans tiny) _

lemma budgets : rowCost q * splitAt n q splitCut ≤ splitAt n q thinCut ∧
    rowCost q * (splitAt n q splitCut)⁻¹ ≤ (splitAt n q wideCut)⁻¹ := by
  have p := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have r := projection_price cfg tiny
  have y := Nat.cast_nonneg (α:=ℝ) q
  have hn := Nat.one_le_cast (α:=ℝ) |>.mpr cfg.one
  unfold splitAt
  constructor
  · refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
    rw [←rpow_add p]
    apply rpow_le_rpow_of_exponent_le hn
    unfold tick splitCut thinCut
    linarith
  refine (mul_le_mul_of_nonneg_right r (by positivity)).trans ?_
  rw [←rpow_neg p.le,←rpow_add p,←rpow_neg p.le]
  apply rpow_le_rpow_of_exponent_le hn
  unfold tick splitCut wideCut
  linarith

end Diameter250.Split
