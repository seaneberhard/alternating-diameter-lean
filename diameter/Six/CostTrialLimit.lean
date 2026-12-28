import Six.CostTrialDivisor
import Six.PromoHistories

/-!
The normalisation of the prediction estimate in paper.tex, lines
3045–3056. Both summands fit the same exponent. The added 0.00005
in the denominator absorbs the divisor count and all fixed factors.
-/

namespace Six.CostTrialLimit
open Real Diameter250 CyclePredict

private lemma constants {L : ℝ} (hl : 10^60 ≤ L) :
    3 * (1 + L) + 3^24 ≤ (10 : ℝ)^(-102 : ℤ) * L^10 := by
  have hp : 0 ≤ L := by linarith only [hl]
  have h9 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^60) hl 9
  have h10 := mul_le_mul_of_nonneg_right h9 hp
  rw [← pow_succ] at h10
  norm_num at h10 ⊢
  linarith only [hl, h10]

private lemma wide {x F δ y : ℝ} {a : ℕ} (hx : 1 ≤ x) (hF : 0 < F)
    (hf : F ≤ x^(0.524:ℝ)) (ha : a ≤ 23)
    (hy : 1 - δ - a * (δ - 0.524) ≤ y) :
    x * (3 * (F / x^δ)) ^ (a + 1) ≤ 3^24 * F * x^y := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hratio : F / x^δ ≤ x^((0.524:ℝ)-δ) := by
    rw [rpow_sub hp]
    exact div_le_div_of_nonneg_right hf (by positivity)
  have hr := pow_le_pow_left₀ (by positivity) hratio a
  have h3 : (3:ℝ)^(a+1) ≤ 3^24 := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    x * (3 * (F / x^δ)) ^ (a + 1) =
      3^(a+1) * F * (x^(1-δ) * (F / x^δ)^a) := by
        rw [mul_pow, pow_succ (F / x^δ), rpow_sub hp, rpow_one]
        ring
    _ ≤ 3^24 * F * (x^(1-δ) * (x^((0.524:ℝ)-δ))^a) := by gcongr
    _ ≤ 3^24 * F * x^y := by
      rw [← rpow_mul_natCast hp.le, ← rpow_add hp]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx
        (by linarith only [hy])) (by positivity)

theorem normalizer {n d a : ℕ} {u : Equiv.Perm (Fin n)} {δ : ℝ}
    (hn : Room n) (peak : Peak u d)
    (hf : ((colour u d).card:ℝ) ≤ (n:ℝ)^(0.524:ℝ)) (ha : a ≤ 23)
    (hd : (d.divisors.card:ℝ) ≤ (n:ℝ)^(0.000001:ℝ)) :
    PromoHistories.limit u d a ((colour u d).card / (n:ℝ)^δ) /
      exp (log (colour u d).card +
         (max 0 (1-δ-a*(δ-0.524))+0.00005)*log n) ≤ (10:ℝ)^(-102:ℤ) := by
  let F := ((colour u d).card : ℝ)
  let y := max 0 (1-δ-a*(δ-0.524))
  have hy : 0 ≤ y := le_max_left _ _
  have hp := hn.pos
  have hl := hn.plus
  have hF : 0 < F := Nat.cast_pos.mpr (Finset.card_pos.mpr peak.positive)
  have hw := wide (δ := δ) hn.one.le hF hf ha
    (show 1-δ-a*(δ-0.524) ≤ y + 0.000001 by
      have : 1-δ-a*(δ-0.524) ≤ y := le_max_right _ _
      linarith)
  have hd' : (d.divisors.card:ℝ) ≤ (n:ℝ)^(y + 0.000001) :=
    hd.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
  have hpow := hn.power (x := y + 0.000001) (y := y + 0.00005) (by linarith)
  rw [div_le_iff₀ (exp_pos _)]
  unfold PromoHistories.limit
  rw [Fintype.card_fin, exp_add, exp_log hF, mul_comm (y + 0.00005),
    ← rpow_def_of_pos hp]
  calc
    _ ≤ 3 * (F * (1 + log (n:ℝ)) * (n:ℝ)^(y + 0.000001)) +
         3^24 * F * (n:ℝ)^(y + 0.000001) := by
         apply add_le_add _ hw
         exact mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_left hd' (by positivity)) (by norm_num)
    _ = (3 * (1 + log (n:ℝ)) + 3^24) * (F * (n:ℝ)^(y + 0.000001)) := by ring
    _ ≤ ((10:ℝ)^(-102:ℤ) * log (n:ℝ)^10) * (F * (n:ℝ)^(y + 0.000001)) :=
      mul_le_mul_of_nonneg_right (constants hn.long) (by positivity)
    _ = (10:ℝ)^(-102:ℤ) * (F * (log (n:ℝ)^10 * (n:ℝ)^(y + 0.000001))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hF.le)
      (by positivity)

end Six.CostTrialLimit
