import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit cutoff estimates for the two-involution path count, paper.tex
lines 608–615, at the fixed-letter thresholds used for exponent 6.22. -/

namespace Six.OrbitCutoff

open Real

private theorem absorb {x : ℝ} (hx : 0 < x) (hn : 10^12 ≤ log x) :
    16 * (⌈10 * log x⌉₊ : ℝ) < x ^ (0.005 : ℝ) := by
  have hlog : 0 ≤ log x := by linarith only [hn]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 10 * log x by positivity)
  have hexp : log x / 400 ≤ exp (log x / 400) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ < (log x / 400)^2 := by
      linarith only [hn, hceil, mul_le_mul_of_nonneg_right hn hlog]
    _ ≤ exp (log x / 400)^2 := pow_le_pow_left₀ (by positivity) hexp 2
    _ = _ := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hx]
      congr 1
      push_cast
      ring

/-- All size conditions for the first two factorial moments hold at the
same degree. The hypotheses allow the full interval of fixed-letter counts. -/
theorem cutoff (n f : ℕ) (hn : (10^12 : ℝ) ≤ Real.log n)
    (hf : (n : ℝ) ^ (0.5054 : ℝ) ≤ f) (hf' : (f : ℝ) ≤ (n : ℝ) ^ (0.808 : ℝ)) :
    let s := ⌈10 * Real.log n⌉₊
    let δ := (n : ℝ) ^ (-0.005 : ℝ)
    0 < δ ∧ δ ≤ 1/8 ∧ 16 * (s : ℝ) * δ < 1 ∧ (n : ℝ) ≤ δ * (f : ℝ)^2 ∧
    (2 * (s : ℝ))^2 ≤ δ * n ∧ s * (f+1+s) ≤ n ∧ 2*s+2 ≤ n ∧
    8 ≤ n ∧ 1 / (n : ℝ) ≤ δ := by
  let s := ⌈10 * Real.log n⌉₊
  let X := (n : ℝ) ^ (0.005 : ℝ)
  let Y := (n : ℝ) ^ (0.808 : ℝ)
  have hn₀ : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    norm_num [hz] at hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have one : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn₀
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hs : 1 ≤ (s : ℝ) := by
    have hs' : 10 * Real.log n ≤ (s : ℝ) := Nat.le_ceil _
    linarith only [hn, hs']
  have hsX : 16 * (s : ℝ) < X := absorb hp hn
  have hXY : X ≤ Y := Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have hXn : X ≤ (n : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have hmul : X * Y ≤ (n : ℝ) := by
    unfold X Y
    rw [← Real.rpow_add hp]
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have hi : (n : ℝ) ^ (-0.005 : ℝ) = 1 / X := by
    rw [Real.rpow_neg hp.le, one_div]
  change 0 < (n : ℝ) ^ (-0.005 : ℝ) ∧ _
  rw [hi]
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith only [hsX, hs]),
    ?_, ?_, ?_, ?_, ?_, ?_, one_div_le_one_div_of_le hX hXn⟩
  · rw [← mul_div_assoc, mul_one, div_lt_iff₀ hX, one_mul]
    exact hsX
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hX]
    calc
      _ ≤ ((n : ℝ) ^ (0.5054 : ℝ)) ^ 2 := by
        unfold X
        rw [sq, ← Real.rpow_add hp]
        calc
          _ = (n : ℝ) ^ ((1:ℝ) + 0.005) := by rw [Real.rpow_add hp, Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by norm_num)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hf 2
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hX]
    calc
      _ ≤ X^2 * X := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hsX, hs]) 2) hX.le
      _ = (n : ℝ)^((0.005:ℝ) + 0.005 + 0.005) := by
        rw [sq, Real.rpow_add hp, Real.rpow_add hp]
      _ ≤ _ := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  · have hu : (f : ℝ) + 1 + s ≤ 3 * Y := by
      change (f : ℝ) ≤ Y at hf'
      linarith only [hf', hs, hsX, hXY]
    have hsn : (s : ℝ) * (f+1+(s : ℝ)) ≤ (n : ℝ) := by
      calc
        _ ≤ (s : ℝ) * (3 * Y) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = (3 * s) * Y := by ring
        _ ≤ X * Y := mul_le_mul_of_nonneg_right (by linarith only [hsX, hs]) hY.le
        _ ≤ _ := hmul
    exact_mod_cast hsn
  · have hsn : 2 * (s : ℝ) + 2 ≤ n := by linarith only [hsX, hs, hXn]
    exact_mod_cast hsn
  · have hsn : (8 : ℝ) ≤ n := by linarith only [hsX, hs, hXn]
    exact_mod_cast hsn

end Six.OrbitCutoff
