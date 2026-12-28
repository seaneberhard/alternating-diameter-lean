import Six.BlockStopBudget
import Six.BlockStopInnerSize

/-! Reset costs for the early fixed-letter exit, paper.tex 2469–2473,
2693–2698 and 3231–3238. The reset at projection level p uses a route
on 4p letters. The opening threshold already supplies the needed slack. -/

namespace Six.BlockStopInnerBudget

open Real Diameter250 RouteLate Babai.Alt

variable {n p : ℕ}

private theorem large (hn : Room n) (hp : start n < p) : 512^2 ≤ (p : ℝ) :=
  (pow_le_pow_left₀ (by norm_num) (show 512 ≤ log (n : ℝ) by linarith only [hn.long]) 2).trans
    ((start_sq n).trans (Nat.cast_le.mpr hp.le))

theorem ordinary (hn : Room n) (hp : start n < p) (ht : (p : ℝ) ≤ (n : ℝ)^(0.0105 : ℝ)) :
    ((4*p : ℕ) : ℝ) * 2^depth 2.057 (4*p) ≤ ((p : ℝ)^3)^2 := by
  have hl := large hn hp
  have hm := (BlockStopInnerSize.size hn hp ht).1
  have hsq : 512 ≤ (p : ℝ)^2 :=
    (show 512 ≤ (p : ℝ) by linarith only [hl]).trans (le_self_pow₀
      (by linarith only [hl]) (by decide))
  apply le_trans (mul_le_mul_of_nonneg_left (BlockStopBudget.depth_power hm) (Nat.cast_nonneg _))
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ (p : ℝ)^4 by positivity)]

theorem displacement (hn : Room n) (hp : start n < p) (ht : (p : ℝ) ≤ (n : ℝ)^(0.0105 : ℝ)) :
    2 * ((√(kappa n))^depth 2.057 (4*p) * 1.629 *
      ((4*p : ℕ) : ℝ)^(2.354225171 : ℝ)) ≤ (p : ℝ)^3 := by
  have hK := BlockStopInnerSize.path hn hp ht
  have hl := large hn hp
  have hp1 : 1 ≤ (p : ℝ) := by linarith only [hl]
  have hκ : (√(kappa n))^depth 2.057 (4*p) ≤ 2 := by
    apply le_trans _ hK.2
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hK.1, by nlinarith only [hK.1]⟩
  have hm : ((4*p : ℕ) : ℝ)^(2.354225171 : ℝ) ≤ 64 * (p : ℝ)^(2.354225171 : ℝ) := by
    push_cast
    rw [mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (show (2.354225171 : ℝ) ≤ ((3 : ℕ) : ℝ) by norm_num))
    rw [rpow_natCast]
    norm_num
  have hs : 2 * (2 * 1.629 * 64) ≤ √(p : ℝ) :=
    (show (2 : ℝ) * (2 * 1.629 * 64) ≤ 512 by norm_num).trans (Real.le_sqrt_of_sq_le hl)
  calc
    _ ≤ 2 * (2 * 1.629 * (64 * (p : ℝ)^(2.354225171 : ℝ))) := by gcongr
    _ ≤ √(p : ℝ) * (p : ℝ)^(2.354225171 : ℝ) := by
      rw [← mul_assoc (2 * 1.629 : ℝ), ← mul_assoc (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ (p : ℝ)^3 := by
      rw [sqrt_eq_rpow, ← rpow_add (zero_lt_one.trans_le hp1), ← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hp1 (by norm_num)

end Six.BlockStopInnerBudget
