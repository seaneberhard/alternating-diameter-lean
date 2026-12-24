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


/-- Use a longer prediction list when the volume grows faster.
The interpolation parameter is the fraction of the volume increase
needed to pay for a step on its own. -/
structure ScalePoint where
  x : ℝ
  lo : 0 ≤ x
  hi : x ≤ 1

lemma ScalePoint.product (z : ScalePoint) (q : ℕ) :
    0 ≤ z.x * (q:ℝ) ∧ z.x * (q:ℝ) ≤ q :=
  ⟨mul_nonneg z.lo (Nat.cast_nonneg _), mul_le_of_le_one_left (Nat.cast_nonneg _) z.hi⟩

def tick : ℝ := 6/10^6
def stride (z : ScalePoint) : ℝ := (36+384*z.x)/10^7
def advance (z : ScalePoint) : ℝ := (833-813*z.x)/10^6
def dampen : ℝ := 26/10^7
def splitCut (z : ScalePoint) : ℝ := (8434-7115*z.x)/10^6
def thinCut (z : ScalePoint) : ℝ := (8428-7115*z.x)/10^6
def wideCut (z : ScalePoint) : ℝ := (8440-7115*z.x)/10^6
def thinLimit (z : ScalePoint) : ℝ := (16778-14230*z.x)/10^6
def thinDecay (z : ScalePoint) : ℝ := (911-813*z.x)/10^6
def wideDecay : ℝ := 9340/10^6
def thinDebit : ℝ := 340/10^6
def wideDebit : ℝ := 66/1000

lemma thin_ladder (z : ScalePoint) :
    Tails.Ladder 1550 (9/10*(thinDebit+3/10000)) (thinLimit z) (thinDecay z) := by
  constructor <;> norm_num [thinLimit,thinDecay,thinDebit,Tails.momentPower,Tails.edge]
  all_goals linarith only [z.lo,z.hi]

lemma wide_ladder : Tails.Ladder 14 (9/10*(wideDebit+3/10000)) (238/1000) wideDecay := by
  constructor <;> norm_num [wideDecay,wideDebit,Tails.momentPower,Tails.edge]

variable {phase : ScalePoint}
variable (cfg : WideSetup n k q (stride phase)) (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick)

include cfg

lemma five : k ≤ 5*q := by have := cfg.hi;have := cfg.bottom;omega

lemma length_pos : 1 ≤ q := by have := five cfg;have := cfg.pos;omega

lemma four : 4 ≤ (n:ℝ)^((stride phase)*q) := by
  have h := cfg.excess (show 0 ≤ k by omega)
  norm_num at h
  linarith only [h]

include tiny

lemma low_cost {j : ℕ} (cut : j ≤ 3*q) : (8*(k:ℝ))^j ≤ (n:ℝ)^(5*(stride phase)*q) := by
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  refine (pow_le_pow_left₀ (by positivity) tiny j).trans ?_
  rw [←rpow_mul_natCast pos.le]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  unfold tick stride
  linarith only [show (j:ℝ) ≤ 3*q by exact_mod_cast cut,(phase.product q).1,Nat.cast_nonneg (α:=ℝ) q]

lemma count_shapes : countShapes q ≤ (n:ℝ)^(5*(stride phase)*q) := by
  have := cfg.lo
  have y := length_pos cfg
  have b : 8*(q:ℝ) ≤ 8*k := by exact_mod_cast (by omega : 8*q ≤ 8*k)
  exact (count_price (le_refl q) b cfg.base_size).trans (low_cost cfg tiny (by omega))

lemma count_patterns (hh : h ≤ 2*q) : patternLoss h ≤ (n:ℝ)^(15*stride phase*q) := by
  have := cfg.lo
  have y := length_pos cfg
  have g := cfg.bottom
  have r := cfg.hi
  have b : 8*(h:ℝ) ≤ 8*k := by exact_mod_cast (by omega : 8*h ≤ 8*k)
  refine (pattern_price (le_refl h) b cfg.base_size).trans ?_
  refine (pow_le_pow_left₀ (by positivity) tiny _).trans ?_
  rw [←rpow_mul_natCast (Nat.cast_nonneg (α:=ℝ) n)]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  unfold tick stride
  push_cast
  linarith only [show 4*(h:ℝ)+2 ≤ 9*q by exact_mod_cast (by omega : 4*h+2 ≤ 9*q),
    (phase.product q).1]

lemma projection_price : rowCost q ≤ (n:ℝ)^(tick*q) := by
  rw [rowCost,←mul_pow,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have := cfg.lo
  exact pow_le_pow_left₀ (by positivity) ((show 2*(q:ℝ) ≤ 8*k by
    exact_mod_cast (by omega : 2*q ≤ 8*k)).trans tiny) _

lemma budgets : rowCost q * splitAt n q (splitCut phase) ≤ splitAt n q (thinCut phase) ∧
    rowCost q * (splitAt n q (splitCut phase))⁻¹ ≤ (splitAt n q (wideCut phase))⁻¹ := by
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
