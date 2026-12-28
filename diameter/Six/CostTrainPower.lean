import Six.CostLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Power terms used for the estimates of θ and ξ in the training fee
(short-conjugates.tex, lines 3061–3071 and 3104–3152).
The integer certificate bounds the logarithm on both sides before
applying the reciprocal exponent. The two logarithms involving
`max b 100000` keep their arguments at least one even in the first row.
-/
namespace Six.CostTrainPower

open Six.CostLog

noncomputable def term (num : ℝ) (j : ℕ) (b H G : ℝ) :=
  (num * (1.434:ℝ)^j / b^H)^(1/G) - 1

/-- Fixed denominators are 100, 100000, 10, 100 and 10^10 for
`num`, `b`, `H`, `G` and `E` respectively. -/
def check (num j b H G E : ℕ) : Bool :=
  let m := max b 100000
  decide (100 ≤ num ∧ 0 < b ∧ 0 < G ∧
    10 * H * upper m 100000 <
      100 * (lower num 100 + j * lower 1434 1000) + 10 * H * lower m b ∧
    100 * (upper num 100 + j * upper 1434 1000) + 10 * H * upper m b ≤
      G * lower (10000000000 + E) 10000000000 + 10 * H * lower m 100000)


private theorem criterion {num b H G T : ℝ} {j : ℕ} (hn : 0 < num)
    (hb : 0 < b) (hg : 0 < G) (ht : 0 ≤ T)
    (hlo : 0 < Real.log num + j * Real.log 1.434 - H * Real.log b)
    (hhi : Real.log num + j * Real.log 1.434 - H * Real.log b ≤ G * Real.log (1 + T)) :
    0 < term num j b H G ∧ term num j b H G ≤ T := by
  let v := num * (1.434 : ℝ)^j / b^H
  have hv : 0 < v := by unfold v; positivity
  have hlog : Real.log (v ^ (1/G)) =
      (Real.log num + j * Real.log 1.434 - H * Real.log b) / G := by
    rw [Real.log_rpow hv]
    unfold v
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul hn.ne' (by positivity), Real.log_pow, Real.log_rpow hb]
    ring
  have hpos : 1 < v ^ (1/G) := by
    rw [← Real.log_lt_log_iff (by norm_num) (by positivity), Real.log_one, hlog]
    exact div_pos hlo hg
  have hle : v ^ (1/G) ≤ 1 + T := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), hlog, div_le_iff₀ hg,
        mul_comm (Real.log _)]
    exact hhi
  exact ⟨sub_pos.2 hpos, sub_le_iff_le_add'.2 hle⟩


theorem sound {num j b H G E : ℕ} (ok : check num j b H G E = true) :
    0 < term (num/100) j (b/100000) (H/10) (G/100) ∧
    term (num/100) j (b/100000) (H/10) (G/100) ≤ (E:ℝ)/10000000000 := by
  unfold check at ok
  dsimp only at ok
  obtain ⟨hn, hb, hg, hL, hU⟩ := of_decide_eq_true ok
  let m := max b 100000
  have hm : 0 < m := hb.trans_le (le_max_left _ _)
  have hN := bounds (a := num) (b := 100) (by decide) hn
  have hF := bounds (a := 1434) (b := 1000) (by decide) (by decide)
  have hP := bounds (a := m) (b := 100000) (by decide) (le_max_right _ _)
  have hQ := bounds (a := m) (b := b) hb (le_max_left _ _)
  have hE := bounds (a := 10000000000 + E) (b := 10000000000) (by decide)
    (Nat.le_add_right _ _)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hN hP hE hF
  rw [show (1434 : ℝ) / 1000 = 1.434 by norm_num] at hF
  rw [show ((10000000000 : ℝ) + E) / 10000000000 = 1 + E / 10000000000 by ring] at hE
  have hbLog : Real.log ((b : ℝ) / 100000) =
      Real.log ((m : ℝ) / 100000) - Real.log ((m : ℝ) / b) := by
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
    ring
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hH : 0 ≤ (H : ℝ) := by positivity
  have hG : 0 ≤ (G : ℝ) := by positivity
  have hnum : 0 < num := by omega
  have hL' : 10 * (H : ℝ) * upper m 100000 <
      100 * ((lower num 100 : ℝ) + j * (lower 1434 1000 : ℝ)) + 10 * H * (lower m b : ℝ) := by
    exact_mod_cast hL
  have hU' : 100 * ((upper num 100 : ℝ) + j * (upper 1434 1000 : ℝ)) + 10 * H * (upper m b : ℝ) ≤
      (G : ℝ) * lower (10000000000 + E) 10000000000 + 10 * H * (lower m 100000 : ℝ) := by
    exact_mod_cast hU
  apply criterion (by positivity) (by positivity) (by positivity) (by positivity)
  · rw [hbLog]
    linarith only [hL', hN.1, mul_le_mul_of_nonneg_left hF.1 hj,
      mul_le_mul_of_nonneg_left hP.2 hH, mul_le_mul_of_nonneg_left hQ.1 hH]
  · rw [hbLog]
    linarith only [hU', hN.2, mul_le_mul_of_nonneg_left hF.2 hj,
      mul_le_mul_of_nonneg_left hP.1 hH, mul_le_mul_of_nonneg_left hQ.2 hH,
      mul_le_mul_of_nonneg_left hE.1 hG]

end Six.CostTrainPower
