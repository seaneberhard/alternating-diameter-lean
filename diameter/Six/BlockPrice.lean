import Six.BlockScore
import Six.BlockGridG
import Six.BlockGrid

/-!
# The entropy grid constant

Paper.tex 2810–2832. The numerical inequality holds throughout the indicated
range of real y. In particular it covers all mesh points and both choices
of multiplier, including a step which crosses a block boundary.
-/

namespace Six.BlockPrice

open Real BlockNext BlockRound BlockCap BlockGrid BlockGridG BlockRatio BlockScore

noncomputable section

private theorem M_log (i : Fin 4) :
    log ((M i : ℝ) / d i) ≤ logUpper i := by
  fin_cases i <;> norm_num [M, d, logUpper]
  · rw [show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9]

private theorem small_loss {i : Fin 4} {k : ℕ} (hdk : d i ≤ k) (hk : 6 ≤ k) :
    log ((M i : ℝ) / k) ≤ lossUpper i := by
  by_cases hi : i = 3
  · subst i
    change log ((24 : ℝ) / k) ≤ 1.38630
    have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : (24 : ℝ) / k ≤ 2^2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    apply (Real.log_le_log (by positivity) h4).trans
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hm : 0 < (M i : ℝ) := Nat.cast_pos.mpr ((d_pos i).trans (d_lt_M i))
  rw [show lossUpper i = logUpper i by
    fin_cases i <;> first | rfl | exact absurd rfl hi]
  apply le_trans _ (M_log i)
  exact Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left hm.le hd (Nat.cast_le.mpr hdk))

private theorem tiny_loss :
    -(0.0054 : ℝ) ≤ 0.0696 * log ((4 + 1/2) / (24 + 1/2)) + 0.126 / 2 * log (24/4) := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < ((24 + 1/2) / (4 + 1/2) : ℝ) / (3^3 / 5) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (x := 3^3) (by norm_num) (by norm_num), Real.log_pow,
      ← inv_div (4 + 1/2) (24 + 1/2), Real.log_inv] at h
  rw [show (24 : ℝ) / 4 = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  norm_num at h ⊢
  linarith only [h, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_two_gt_d9,
    Real.log_three_gt_d9]

private theorem compensate {i j : Fin 4} (hij : i ≤ j) {k : ℕ}
    (hdk : d i ≤ k) (hkM : k ≤ M i) (hk : k = 4 ∨ 6 ≤ k) :
    -charge i j k ≤ log (G (d i) k (B i) / G (d i) (M i) (B i)) +
      a j / 2 * log ((M i : ℝ) / k) := by
  rcases hk with rfl | hk
  · have hi : i = 3 := by
      fin_cases i <;> first | rfl | norm_num [d] at hdk
    subst i
    have hj : j = 3 := by omega
    subst j
    have h := log_G_mid hdk hkM (B_pos 3).le
    norm_num [B, a, M, charge] at h ⊢
    have t := tiny_loss
    norm_num at t
    linarith only [t, h]
  · have hk' : 0 < k := by omega
    have hk'' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk'
    have hp := Real.log_nonneg (show (1 : ℝ) ≤ M i / (k : ℝ) from
      (one_le_div hk'').2 (Nat.cast_le.mpr hkM))
    have h := log_G hdk hkM (B_pos i).le hk'
    rw [← inv_div (M i : ℝ) (k : ℝ), Real.log_inv] at h
    have hr := mul_le_mul (le_max_right (0 : ℝ) (B i - a j / 2))
      (small_loss hdk hk) hp (le_max_left _ _)
    simp only [charge, show k ≠ 4 by omega, ↓reduceIte]
    linarith only [h, hr]

private theorem z_log {u v z y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hy : 0 < y) (hz : z = 333 * u / (v * y ^ 2)) :
    -0.86305 + (1 - 15.609375 / z) + log v - log u ≤
      -2 * log (1.015 * y / 3.05) := by
  have hp : 0 < z := by rw [hz]; positivity
  have ht := Real.log_le_sub_one_of_pos (show 0 < 15.609375 / z by positivity)
  have hx := Real.log_le_log (show 0 < 1.015 * y / 3.05 by positivity)
    (show 1.015 * y / 3.05 ≤ y / 3 by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hy])
  rw [Real.log_div hy.ne' (by norm_num)] at hx
  have he : (15.609375 : ℝ) / z = 3 * v * y^2 / (2^6 * u) := by
    rw [hz]
    field_simp
    <;> ring
  rw [he, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hv.ne',
    Real.log_mul (by positivity) hu.ne', Real.log_pow, Real.log_pow, ← he] at ht
  norm_num at ht
  linarith only [ht, hx, Real.log_three_gt_d9, Real.log_two_lt_d9]

private theorem log_price {i j : Fin 4} (hij : i ≤ j) {k : ℕ} {z y S' : ℝ}
    (hdk : d i ≤ k) (hkM : k ≤ M i) (hk : k = 4 ∨ 6 ≤ k)
    (hy : 0 < y) (hS : S i ≤ S') (hz : z = 333 * k / ((d i : ℝ) * y ^ 2)) :
    base i j k + a j / 2 * (1 - 15.609375 / z) ≤
      log (G (d i) k (B i) / G (d i) (M i) (B i)) +
      a j * log S' - a j * log (1.015 * y / 3.05) := by
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr ((d_pos i).trans_le hdk)
  have hm : 0 < (M i : ℝ) := Nat.cast_pos.mpr ((d_pos i).trans (d_lt_M i))
  have ht := compensate hij hdk hkM hk
  have hu := M_log i
  rw [Real.log_div hm.ne' hk'.ne'] at ht
  rw [Real.log_div hm.ne' hd.ne'] at hu
  have hlog := (log_S_lower i).trans (Real.log_le_log (S_pos i) hS)
  have hq : -0.86305 + 2 * scaleLower i - logUpper i +
      (1 - 15.609375 / z) + (log (M i) - log k) ≤
      2 * log S' - 2 * log (1.015 * y / 3.05) := by
    linarith only [z_log hk' hd hy hz, hu, hlog]
  unfold base
  linarith only [ht, mul_le_mul_of_nonneg_left hq (a_nonneg j)]

private theorem product {p y S' u b : ℝ} (hp : 15 ≤ p)
    (hy : 0 < y) (hS : 0 < S') (hu : 0 < u)
    (h : -0.112 ≤ log u + b * log S' - b * log y - 1 / (p - 0.55)) :
    0.447 * y ^ b < 0.49999 * (1 - 1/p) * u * S' ^ b := by
  have hp' : 0 < p := by linarith
  have hq : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_iff₀ hp').2 (by linarith))
  have ht := log_goal
  rw [Real.log_div (by norm_num) (by norm_num)] at ht
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hu.ne',
    Real.log_mul (by norm_num) hq.ne', Real.log_rpow hy, Real.log_rpow hS]
  linarith only [h, ht, log_prob hp]

theorem grid {i j : Fin 4} (hij : i ≤ j) {y S' : ℝ}
    (hy : 4 ≤ y) (hS : S i ≤ S') (hys : y ≤ 4*S') :
    0.447 * (1.015 * y / 3.05) ^ a j <
      0.49999 * (1 - 1 / P i y) *
      (G (d i) (2 * trials i y) (B i) / G (d i) (M i) (B i)) * S' ^ a j := by
  have hy' : 0 < y := by linarith only [hy]
  have hp : 15 ≤ P i y := by linarith only [P_lower i hy]
  have hS' := (S_pos i).trans_le hS
  have hG := zero_lt_one.trans_le (G_one_le (d i) (M i) (B_pos i).le)
  obtain ⟨hdk, hkM⟩ := trials_range i y
  rcases lt_or_eq_of_le hkM with h | h
  · have hg := zero_lt_one.trans_le (G_one_le (d i) (2 * trials i y) (B_pos i).le)
    apply product hp (by positivity) hS' (div_pos hg hG)
    let z := 333 * ((2 * trials i y : ℕ) : ℝ) / ((d i : ℝ) * y ^ 2)
    obtain ⟨hl, hu⟩ := z_bounds i hy rfl h
    have h4 : 2 * trials i y = 4 ∨ 6 ≤ 2 * trials i y := by
      have := d_ge i
      omega
    have hz : P i y - 0.55 = 35.45 - z := by
      unfold z P
      push_cast
      ring
    rw [hz]
    exact (score hij hdk h4 hl hu).trans (sub_le_sub
      (log_price hij hdk h.le h4 hy' hS rfl) le_rfl)
  · rw [h, div_self hG.ne', mul_one]
    exact saturated hp (a_nonneg j) (by fin_cases j <;> norm_num [a]) hS' hy' hys

end
end Six.BlockPrice
