import Six.BlockCap

/-!
# Product ratios in the entropy price

Paper.tex, lines 2811–2833. The midpoint estimate gives the cost of
the uncompleted powers. On reaching all powers only the radius bound
is needed.
-/

namespace Six.BlockGridG

open Real Six.BlockRound

theorem log_G_mid {d k M : ℕ} {B : ℝ} (hdk : d ≤ k) (hkM : k ≤ M) (hB : 0 ≤ B) :
    B * Real.log (((k : ℝ) + 1/2) / ((M : ℝ) + 1/2)) ≤
      Real.log (G d k B / G d M B) := by
  have hdk' := zero_lt_one.trans_le (G_one_le d k hB)
  have hkM' := zero_lt_one.trans_le (G_one_le k M hB)
  have h := (Real.log_le_iff_le_exp hkM').mpr (G_le_exp k M hB)
  have h' := h.trans (mul_le_mul_of_nonneg_left (BlockCap.midpoint hkM) hB)
  rw [Real.log_div (by positivity) (by positivity)] at h'
  rw [Real.log_div (by positivity) (by positivity), G_split hdk hkM,
    Real.log_div hdk'.ne' (mul_pos hdk' hkM').ne', Real.log_mul hdk'.ne' hkM'.ne']
  linarith only [h']

theorem log_G {d k M : ℕ} {B : ℝ} (hdk : d ≤ k) (hkM : k ≤ M) (hB : 0 ≤ B)
    (hk : 0 < k) :
    B * Real.log ((k : ℝ) / (M : ℝ)) ≤ Real.log (G d k B / G d M B) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr (hk.trans_le hkM)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hB)
    (log_G_mid hdk hkM hB)
  rw [div_le_div_iff₀ hM' (by positivity)]
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hkM]

private theorem terminal :
    (0.447 : ℝ) * (1.015*4/3.05) ^ (0.126 : ℝ) < 0.49999*(1-1/15) := by
  rw [mul_comm, ← lt_div_iff₀ (by norm_num), Real.rpow_def_of_pos (by norm_num),
    ← Real.lt_log_iff_exp_lt (by norm_num)]
  have hl := Real.le_log_one_add_of_nonneg
    (show (0 : ℝ) ≤ 0.49999*(1-1/15)/0.447 - 1 by norm_num)
  rw [show (1 : ℝ) + (0.49999*(1-1/15)/0.447 - 1) = 0.49999*(1-1/15)/0.447 by ring] at hl
  have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.015*4/3.05 by norm_num)
  linarith only [hl, hu]

theorem saturated {p a S y : ℝ} (hp : 15 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 0.126)
    (hS : 0 < S) (hy : 0 < y) (hy' : y ≤ 4*S) :
    0.447 * (1.015*y/3.05)^a < 0.49999*(1-1/p)*S^a := by
  have hratio : 1.015*y/3.05 ≤ 1.015*4/3.05*S := by
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy' (by norm_num)) (by norm_num)
  have hp' : 1/p ≤ 1/15 := one_div_le_one_div_of_le (by norm_num) hp
  have hc : 0.49999*(1-1/15) ≤ 0.49999*(1-1/p) := by linarith only [hp']
  have hSa := Real.rpow_pos_of_pos hS a
  have hb := Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ 1.015*4/3.05 by norm_num) ha'
  calc
    0.447 * (1.015*y/3.05)^a ≤ 0.447 * (1.015*4/3.05*S)^a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio ha) (by norm_num)
    _ = 0.447 * (1.015*4/3.05)^a * S^a := by
      rw [Real.mul_rpow (by norm_num) hS.le, mul_assoc]
    _ < _ := mul_lt_mul_of_pos_right
      ((lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num)) terminal).trans_le hc) hSa

end Six.BlockGridG
