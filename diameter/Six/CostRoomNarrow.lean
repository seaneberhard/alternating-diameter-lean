import Six.CostTrainTail

/-!
Ceilings in the price of the two narrow records, short-conjugates.tex,
lines 3056–3075. Here U is the quantity ξU of the paper, W is B_*,
m is the length of one full narrow record, and h is its initial length.
-/

namespace Six.CostRoomNarrow

open Real

private theorem full_cost {U L a w m : ℝ} (hl : 0 < L) (ha : 0 < a)
    (hw : 0 ≤ w) (hm : m ≤ U / (a*L) + 1) :
    2*m*w*L ≤ U*(2*w/a) + 2*w*L := by
  calc
    _ ≤ 2*(U / (a*L) + 1)*w*L := by gcongr
    _ = _ := by field_simp

/-- The rounding in the numerator of the logarithm costs at most 4L.
Rounding up in the denominator can only lower the price. -/
private theorem log_loss {U L A a m h : ℝ} (hu : 0 < U) (hl : 0 < L)
    (hA : 0 < A) (ha : 0 < a) (ha' : a ≤ 1)
    (hp : 0 < m) (hm : m ≤ U/(a*L) + 1) (hh : 2*U/(A*L) ≤ h) :
    4*U*log (m/h) ≤ 4*U*log (A/(2*a)) + 4*L := by
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hr : m/h ≤ A/(2*a) * (1+a*L/U) := by
    calc
      _ ≤ (U/(a*L)+1)/(2*U/(A*L)) := by gcongr
      _ = _ := by field_simp
  have ht : log (1+a*L/U) ≤ L/U := by
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [add_sub_cancel_left]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hl.le ha') hu.le
  have hs := log_le_log (div_pos hp hh') hr
  rw [log_mul (by positivity) (by positivity)] at hs
  calc
    _ ≤ 4*U*(log (A/(2*a)) + L/U) :=
      mul_le_mul_of_nonneg_left (hs.trans (add_le_add_right ht _)) (by positivity)
    _ = _ := by field_simp

theorem narrow {U L W a : ℝ} {m h l : ℕ}
    (hu : 0 < U) (hl : 0 < L) (hw : 0 ≤ W) (hw' : W < 0.500001)
    (ha : 0 < a) (ha' : a ≤ 1) (hm : m = ⌈U/(a*L)⌉₊)
    (hh : h = min m ⌈2*U/((0.500001-W)*L)⌉₊) (he : h+l=m) :
    2*h*0.500001*L + 2*l*W*L + 4*U*log ((m:ℝ)/h) ≤
      U*CostTrainTail.Cstar (0.500001-W) W a + 6*L := by
  have hA : 0 < 0.500001-W := sub_pos.mpr hw'
  have hp : 0 < (m:ℝ) := by
    rw [hm]
    exact lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  have hmu : (m:ℝ) ≤ U/(a*L) + 1 := by
    rw [hm]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  unfold CostTrainTail.Cstar
  split
  · rename_i hcmp
    have hratio : U/(a*L) ≤ 2*U/((0.500001-W)*L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hcmp (mul_pos hu hl).le]
    have hh' : h = m := hh.trans (min_eq_left (hm.trans_le (Nat.ceil_mono hratio)))
    have hz : l = 0 := by omega
    rw [hh', hz, Nat.cast_zero, mul_zero, zero_mul, zero_mul, add_zero, div_self hp.ne',
      log_one, mul_zero, add_zero]
    linarith only [hl, full_cost hl ha (by norm_num : (0:ℝ) ≤ 0.500001) hmu]
  · rename_i hcmp
    have hratio : 2*U/((0.500001-W)*L) ≤ U/(a*L) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hcmp) (mul_pos hu hl).le]
    have hh' : h = ⌈2*U/((0.500001-W)*L)⌉₊ :=
      hh.trans (min_eq_right ((Nat.ceil_mono hratio).trans_eq hm.symm))
    have hlow : 2*U/((0.500001-W)*L) ≤ (h:ℝ) := by
      rw [hh']
      exact Nat.le_ceil _
    have hhigh : (h:ℝ) ≤ 2*U/((0.500001-W)*L) + 1 := by
      rw [hh']
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hi : 2*(h:ℝ)*(0.500001-W)*L ≤ 4*U + 2*(0.500001-W)*L := by
      calc
        _ ≤ 2*(2*U/((0.500001-W)*L) + 1)*(0.500001-W)*L := by gcongr
        _ = _ := by field_simp; ring
    have hlin : (h:ℝ) + l = m := by exact_mod_cast he
    have hsum := congrArg (fun x : ℝ => x * W * L) hlin
    linarith only [hl, hi, hsum, full_cost hl ha hw hmu, log_loss hu hl hA ha ha' hp hmu hlow]

end Six.CostRoomNarrow
