import Six.CostTrain
import Improved.Scale

/-!
Uniform estimates for the wide tests (paper lines 3011–3027, 3127–3149).
A positive β is bounded away from zero because δ is a whole percentage
and the number of tests is at most 23. The choice of Room leaves enough
space for the length of a shift interval even after rounding down.
-/

namespace Six.CostTrialRates

open Real Diameter250 CostTrainTail

theorem beta_lower {d t : ℕ} (ht : t ≤ 23) (hb : 0 < beta (d / 100) t) :
    0.00000001 ≤ beta (d / 100) t := by
  by_cases ht0 : t = 0
  · norm_num [beta, ht0]
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
  have h : beta (d / 100) t * t * 100000 + (52400 * t + 100005) =
      d * 1000 * ((t : ℝ) + 1) := by
    rw [beta, ite_eq_right ht0]
    field_simp
    ring
  have hlt : (52400 : ℝ) * t + 100005 < d * 1000 * ((t : ℝ) + 1) := by
    rw [← h]
    exact lt_add_of_pos_left _ (by positivity)
  have hn : 52400 * t + 100005 < d * 1000 * (t + 1) := by exact_mod_cast hlt
  have hstep := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt hn)
  push_cast at hstep
  have hmax : (t : ℝ) ≤ 23 := by exact_mod_cast ht
  linarith only [hstep, h, mul_le_mul_of_nonneg_left hmax hb.le]

private theorem shift_size {n : ℕ} {δ : ℝ} (hn : Room n) (hδ : 0.56 ≤ δ) :
    4 * (n : ℝ) ^ (0.524 : ℝ) ≤ (n : ℝ) ^ δ := by
  have hlog : 4 ≤ (log (n : ℝ))^10 :=
    le_trans (by linarith only [hn.L]) (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  exact (mul_le_mul_of_nonneg_right hlog (rpow_pos_of_pos hn.pos _).le).trans
    (hn.power (by linarith only [hδ]))

theorem rates {n d : ℕ} {v : CostTrain.Column} {t : ℕ}
    (hn : Room n) (hδ : 0.56 ≤ (v.delta : ℝ) / 100)
    (hf : (d : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (ht : t ≤ 23) (hb : 0 < beta (v.delta / 100) t) :
    4 * d ≤ ⌊(n : ℝ) ^ ((v.delta : ℝ) / 100)⌋₊ ∧
    100000 / ((n : ℝ) - 1) ≤ beta (v.delta / 100) t * log n ∧
    0.00000001 ≤ beta (v.delta / 100) t := by
  have low := beta_lower ht hb
  refine ⟨?_, ?_, low⟩
  · rw [Nat.le_floor_iff (rpow_pos_of_pos hn.pos _).le]
    push_cast
    exact (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 4)).trans
      (shift_size hn hδ)
  · have hsize : (10000 : ℝ) ≤ n := by exact_mod_cast hn.size
    have hu : 100000 / ((n : ℝ) - 1) ≤ 100000 := by
      apply (div_le_iff₀ (sub_pos.mpr hn.one)).mpr
      linarith only [hsize]
    exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right low hn.plus.le, hn.long])

theorem cut {n : ℕ} {v : CostTrain.Column} (hn : Room n)
    (hδ : 0.56 ≤ (v.delta : ℝ) / 100) (F : ℝ) (hf : 0 ≤ F) :
    F ≤ 2 * (F / (n : ℝ) ^ ((v.delta : ℝ) / 100)) *
      ⌊(n : ℝ) ^ ((v.delta : ℝ) / 100)⌋₊ := by
  let x := (n : ℝ) ^ ((v.delta : ℝ) / 100)
  have hx : 2 ≤ x := by
    have h : 1 ≤ (n : ℝ) ^ (0.524 : ℝ) := one_le_rpow hn.one.le (by norm_num)
    exact le_trans (by linarith only [h]) (shift_size hn hδ)
  have hfloor : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one x, hx]
  have hx' : 0 < x := by linarith only [hx]
  calc
    F = F / x * x := (div_mul_cancel₀ _ hx'.ne').symm
    _ ≤ F / x * (2 * (⌊x⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left hfloor (by positivity)
    _ = 2 * (F / x) * (⌊x⌋₊ : ℝ) := by ring

end Six.CostTrialRates
