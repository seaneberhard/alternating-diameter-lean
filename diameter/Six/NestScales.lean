import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The numerical conditions for restricted walks and common-image
conditioning (paper.tex lines 895, 981–995 and 1006–1028). -/

noncomputable section
open Real Filter
namespace Six.NestScales

/-- The norm estimates are squared, so ε denotes an error in norm,
rather than a squared error. -/
structure Scales (n ε η : ℝ) : Prop where
  degree : 2 ≤ n
  pos : 0 < η
  small : η ≤ 1 / 18200
  norm : ε ^ 2 ≤ 1 / 6
  decay : (2 * ε ^ 2)^14 ≤ 1 / (n * (n - 1))
  gap : 4 * ε ^ 2 ≤ η ^ 2
  routing : ∀ k : ℕ, k ≤ ⌈n ^ (0.0305:ℝ)⌉₊ → (k:ℝ) * (204 * η) < 1

theorem scales {n : ℝ} (hn : 2 ≤ n) (h : 2 ≤ n ^ (0.005:ℝ)) :
    Scales n (n ^ (-0.085:ℝ)) (n ^ (-0.08:ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have ηpos : 0 < n ^ (-0.08:ℝ) := by positivity
  have εpos : 0 < n ^ (-0.085:ℝ) := by positivity
  have small : n ^ (-0.08:ℝ) ≤ 1 / 18200 := by
    have he := pow_le_pow_left₀ (by norm_num) h 16
    rw [← rpow_mul_natCast hn0.le, show (0.005:ℝ) * (16:ℕ) = 0.08 by norm_num] at he
    rw [rpow_neg hn0.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [he])
  have gap : 2 * n ^ (-0.085:ℝ) ≤ n ^ (-0.08:ℝ) := by
    calc
      _ ≤ n ^ (0.005:ℝ) * n ^ (-0.085:ℝ) := mul_le_mul_of_nonneg_right h εpos.le
      _ = _ := by rw [← rpow_add hn0]; norm_num
  have sq := pow_le_pow_left₀ (by positivity) gap 2
  refine ⟨hn, ηpos, small, ?_, ?_, by linarith only [sq], ?_⟩
  · have he := pow_le_pow_left₀ ηpos.le small 2
    linarith only [sq, he]
  · calc
      _ ≤ (n ^ (-0.165:ℝ))^14 := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc
          _ ≤ n ^ (0.005:ℝ) * (n ^ (-0.085:ℝ))^2 :=
            mul_le_mul_of_nonneg_right h (sq_nonneg _)
          _ = _ := by
            rw [← rpow_mul_natCast hn0.le, ← rpow_add hn0]
            norm_num
      _ ≤ n ^ (-2:ℝ) := by
        rw [← rpow_mul_natCast hn0.le]
        exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ ≤ _ := by
        rw [rpow_neg hn0.le, rpow_two, ← one_div]
        exact one_div_le_one_div_of_le (mul_pos hn0 (by linarith)) (by nlinarith only [hn0])
  · intro k hk
    have hn' : 1 ≤ n ^ (0.0305:ℝ) := one_le_rpow hn1 (by norm_num)
    have hk' : (k:ℝ) ≤ 2 * n ^ (0.0305:ℝ) := by
      have ha := Nat.ceil_lt_add_one (show 0 ≤ n ^ (0.0305:ℝ) by positivity)
      have hb : (k:ℝ) ≤ ⌈n ^ (0.0305:ℝ)⌉₊ := by exact_mod_cast hk
      linarith only [ha, hb, hn']
    have huge : 408 < n ^ (0.0495:ℝ) := by
      calc
        _ < (2:ℝ)^9 := by norm_num
        _ ≤ (n ^ (0.005:ℝ))^9 := pow_le_pow_left₀ (by norm_num) h _
        _ ≤ _ := by
          rw [← rpow_mul_natCast hn0.le]
          exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc
      _ ≤ (2 * n ^ (0.0305:ℝ)) * (204 * n ^ (-0.08:ℝ)) :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = 408 * (n ^ (0.0305:ℝ) * n ^ (-0.08:ℝ)) := by ring
      _ = 408 / n ^ (0.0495:ℝ) := by
        rw [← rpow_add hn0, show (0.0305:ℝ) + -0.08 = -0.0495 by norm_num,
          rpow_neg hn0.le, div_eq_mul_inv]
      _ < _ := (div_lt_one (by positivity)).mpr huge

theorem eventually_scales :
    ∀ᶠ m : ℕ in atTop,
      Scales m ((m:ℝ) ^ (-0.085:ℝ)) ((m:ℝ) ^ (-0.08:ℝ)) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ),
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show (0 : ℝ) < 0.005 by norm_num)).eventually_ge_atTop 2)]
    with m hm hp
  exact scales hm hp

end Six.NestScales

namespace Six.NestScales

/-- The depth e = ⌊log₁₆ k⌋ used by the tree satisfies this bound as
soon as k ≤ n and n is large enough. -/
theorem levels {n : ℝ} {k : ℕ} (hk : 0 < k) (hkn : (k:ℝ) ≤ n)
    (h : 16 ≤ n ^ (0.005:ℝ)) (hl : log n ≤ n ^ (0.005:ℝ)) :
    (Nat.log 16 k:ℝ) + 1 ≤ n ^ (0.005:ℝ) := by
  have h2 : 2 ≤ log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]
    have e := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at e ⊢
    linarith only [e]
  have hp : (16:ℝ) ^ Nat.log 16 k ≤ n := by
    apply le_trans _ hkn
    exact_mod_cast Nat.pow_log_le_self 16 hk.ne'
  have he := Real.log_le_log (by positivity) hp
  rw [log_pow] at he
  linarith only [h, hl, he, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 16 k))]

theorem eventually_room :
    ∀ᶠ m : ℕ in atTop, 16 ≤ (m:ℝ) ^ (0.005:ℝ) ∧ log m ≤ (m:ℝ) ^ (0.005:ℝ) := by
  have hp : (0:ℝ) < 0.005 := by norm_num
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hp).eventually_ge_atTop 16),
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop hp).bound zero_lt_one)] with m hm h
  have e : |log m| ≤ (m:ℝ) ^ (0.005:ℝ) := by
    simpa only [norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
      using h
  exact ⟨hm, (le_abs_self _).trans e⟩

theorem score_small {n m A B D E : ℝ} {e : ℕ}
    (hn : 1 ≤ n) (hm : 0 < m) (h : 16 ≤ n ^ (0.005:ℝ)) (he : (e:ℝ) + 1 ≤ n ^ (0.005:ℝ))
    (hA : A ≤ n * n ^ (-0.18:ℝ)) (hB : B ≤ n ^ (-0.18:ℝ))
    (hD : D ≤ m^2 * n ^ (-0.01:ℝ)) (hE : E ≤ m * n ^ (-0.18:ℝ)) :
    ((e:ℝ) + 1) * (A / ((n ^ (-0.08:ℝ))^2 * n) + B / (n ^ (-0.085:ℝ))^2) +
      (e:ℝ) * (D / (m / 3)^2 + E / ((m / 3) * n ^ (-0.08:ℝ))) < 1 := by
  have hp : 0 < n := by linarith
  have a : A / ((n ^ (-0.08:ℝ))^2 * n) ≤ n ^ (-0.01:ℝ) := by
    calc
      _ ≤ (n * n ^ (-0.18:ℝ)) / ((n ^ (-0.08:ℝ))^2 * n) :=
        div_le_div_of_nonneg_right hA (by positivity)
      _ = n ^ (-0.18:ℝ) / (n ^ (-0.08:ℝ))^2 := by field_simp
      _ ≤ _ := by
        rw [← rpow_mul_natCast hp.le, ← rpow_sub hp]
        exact rpow_le_rpow_of_exponent_le hn (by norm_num)
  have b : B / (n ^ (-0.085:ℝ))^2 ≤ n ^ (-0.01:ℝ) := by
    refine (div_le_div_of_nonneg_right hB (by positivity : 0 ≤ (n ^ (-0.085:ℝ))^2)).trans ?_
    rw [← rpow_mul_natCast hp.le, ← rpow_sub hp]
    exact rpow_le_rpow_of_exponent_le hn (by norm_num)
  have d : D / (m / 3)^2 ≤ 9 * n ^ (-0.01:ℝ) := by
    calc
      _ ≤ (m^2 * n ^ (-0.01:ℝ)) / (m / 3)^2 :=
        div_le_div_of_nonneg_right hD (by positivity)
      _ = 9 * n ^ (-0.01:ℝ) := by field_simp; ring
  have z : E / ((m / 3) * n ^ (-0.08:ℝ)) ≤ 3 * n ^ (-0.01:ℝ) := by
    calc
      _ ≤ m * n ^ (-0.18:ℝ) / ((m / 3) * n ^ (-0.08:ℝ)) :=
        div_le_div_of_nonneg_right hE (by positivity)
      _ = 3 * (n ^ (-0.18:ℝ) / n ^ (-0.08:ℝ)) := by field_simp
      _ ≤ _ := by
        rw [← rpow_sub hp]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by norm_num))
          (by norm_num)
  calc
    _ ≤ n ^ (0.005:ℝ) * (n ^ (-0.01:ℝ) + n ^ (-0.01:ℝ)) +
        n ^ (0.005:ℝ) * (9 * n ^ (-0.01:ℝ) + 3 * n ^ (-0.01:ℝ)) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity)).trans
          (mul_le_mul_of_nonneg_right he (by positivity))
      · exact (mul_le_mul_of_nonneg_left (add_le_add d z) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity))
    _ = 14 * (n ^ (0.005:ℝ) * n ^ (-0.01:ℝ)) := by ring
    _ = 14 / n ^ (0.005:ℝ) := by
      rw [← rpow_add hp, show (0.005:ℝ) + -0.01 = -0.005 by norm_num,
        rpow_neg hp.le, div_eq_mul_inv]
    _ < _ := (div_lt_one (by positivity)).mpr (by linarith only [h])

/-- Explicit powers sufficient for the strict bound in NestSelection.select.
They follow eventually from lines 949, 964–965 and 977. The relative
centred second-moment allowance n^(-.03) absorbs the constant in line 965. -/
theorem score_lt_one {n m A B D E : ℝ} {e : ℕ}
    (hn : 1 ≤ n) (hm : 0 < m) (h : 16 ≤ n ^ (0.005:ℝ)) (he : (e:ℝ) + 1 ≤ n ^ (0.005:ℝ))
    (hA : A ≤ n * n ^ (-0.18:ℝ)) (hB : B ≤ n ^ (-0.18:ℝ))
    (hD : D ≤ m^2 * n ^ (-0.03:ℝ)) (hE : E ≤ m * n ^ (-0.18:ℝ)) :
    ((e:ℝ) + 1) * (A / ((n ^ (-0.08:ℝ))^2 * n) + B / (n ^ (-0.085:ℝ))^2) +
      (e:ℝ) * (D / (m / 3)^2 + E / ((m / 3) * n ^ (-0.08:ℝ))) < 1 := by
  apply score_small hn hm h he hA hB _ hE
  exact hD.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hn (by norm_num)) (sq_nonneg _))

end Six.NestScales
