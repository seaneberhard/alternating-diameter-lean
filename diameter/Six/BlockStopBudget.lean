import Six.BlockStopSize

/-!
Fixed-letter exit budgets in paper.tex 3234–3238.
The factor from the rounded depth can be bounded by twice the cube of m
for the ordinary length. For displacement we retain the certified weight.
-/

namespace Six.BlockStopBudget

open Real Diameter250 RouteLate

variable {n m : ℕ} {x y : ℝ}

theorem depth_power (hm : 2 ≤ (m : ℝ)) :
    (2 : ℝ) ^ depth 2.057 m ≤ 2 * (m : ℝ)^3 := by
  have hm0 : 0 < (m : ℝ) := by linarith only [hm]
  have hl := log_pos (by norm_num : (1 : ℝ) < 2)
  have hm1 := log_nonneg (show 1 ≤ (m : ℝ) by linarith only [hm])
  have hx : 0 ≤ logb 2 (m : ℝ) := div_nonneg hm1 hl.le
  have hd := Nat.ceil_lt_add_one
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2.057) hx)
  have hd' := mul_le_mul_of_nonneg_right hd.le hl.le
  rw [add_mul, one_mul, logb, mul_assoc, div_mul_cancel₀ _ hl.ne'] at hd'
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_pow]
  unfold depth logb
  push_cast
  linarith only [hd', hm1]

private theorem absorb (hn : Room n) (h : x + 1/10^12 ≤ y) :
    64 * (n : ℝ)^x ≤ (n : ℝ)^y := by
  have hL : 64 ≤ log (n : ℝ)^10 :=
    (show 64 ≤ log (n : ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  exact (mul_le_mul_of_nonneg_right hL (rpow_pos_of_pos hn.pos x).le).trans (hn.power h)

private theorem ordinary_aux (hn : Room n)
    (hm : 2 ≤ (m : ℝ)) (ht : (m : ℝ) ≤ 2 * (n : ℝ)^(0.04795 : ℝ))
    (h : 2*x + 0.04795*4 + 1/10^12 ≤ y*2) :
    (n : ℝ)^(2*x) * (m : ℝ) * 2^depth 2.057 m ≤ ((n : ℝ)^y)^2 := by
  have hd := depth_power hm
  have hr := absorb hn h
  have hp := hn.pos
  rw [rpow_add hp, rpow_mul hp.le 0.04795, rpow_mul hp.le y, rpow_two,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast] at hr
  refine le_trans ?_ hr
  calc
    _ ≤ (n : ℝ)^(2*x) * (2 * (n : ℝ)^(0.04795 : ℝ)) *
        (2 * (2 * (n : ℝ)^(0.04795 : ℝ))^3) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity))
        (hd.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) ht _) (by norm_num)))
          (by positivity) (by positivity)
    _ ≤ _ := by
      linarith only [show 0 ≤ (n : ℝ)^(2*x) * ((n : ℝ)^(0.04795 : ℝ))^4 by positivity]

private theorem displacement_aux (hn : Room n)
    (ht : (m : ℝ) ≤ 2 * (n : ℝ)^(0.04795 : ℝ))
    (hK : 1 ≤ kappa n ∧ kappa n ^ depth 2.057 m ≤ 2)
    (h : x + 0.04795*2.354225171 + 1/10^12 ≤ y) :
    2 * ((n : ℝ)^x * (√(kappa n))^depth 2.057 m * 1.629 * (m : ℝ)^(2.354225171 : ℝ)) ≤
      (n : ℝ)^y := by
  have hp := hn.pos
  have hκ : (√(kappa n))^depth 2.057 m ≤ 2 := by
    apply le_trans _ hK.2
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hK.1, by nlinarith only [hK.1]⟩
  have hm : (m : ℝ)^(2.354225171 : ℝ) ≤ 8 * (n : ℝ)^(0.04795*2.354225171 : ℝ) := by
    apply le_trans (rpow_le_rpow (Nat.cast_nonneg _) ht (by norm_num : (0 : ℝ) ≤ 2.354225171))
    rw [mul_rpow (by norm_num) (rpow_pos_of_pos hp _).le, rpow_mul hp.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_trans (rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (2.354225171 : ℝ) ≤ ((3 : ℕ) : ℝ) by norm_num))
    rw [rpow_natCast]
    norm_num
  have hr := absorb hn h
  rw [rpow_add hp] at hr
  refine le_trans ?_ hr
  calc
    _ ≤ 2 * ((n : ℝ)^x * 2 * 1.629 * (8 * (n : ℝ)^(0.04795*2.354225171 : ℝ))) := by gcongr
    _ ≤ _ := by
      linarith only [show 0 ≤ (n : ℝ)^x * (n : ℝ)^(0.04795*2.354225171 : ℝ) by positivity]

variable (hn : Room n) (hm : m = ⌈(n : ℝ)^(0.04795 : ℝ)⌉₊)
include hn hm

theorem ordinary :
    (n : ℝ)^(2*0.47802 : ℝ) * (m : ℝ) * 2^depth 2.057 m ≤ ((n : ℝ)^(0.591 : ℝ))^2 :=
  ordinary_aux hn (BlockStopSize.size hn hm).1 (BlockStopSize.size hn hm).2.2.1 (by norm_num)

theorem displacement :
    2 * ((n : ℝ)^(0.47802 : ℝ) * (√(kappa n))^depth 2.057 m *
      1.629 * (m : ℝ)^(2.354225171 : ℝ)) ≤ (n : ℝ)^(0.591 : ℝ) :=
  displacement_aux hn (BlockStopSize.size hn hm).2.2.1 (BlockStopSize.path hn hm) (by norm_num)

theorem early_ordinary :
    (n : ℝ)^(2*0.5419 : ℝ) * (m : ℝ) * 2^depth 2.057 m ≤ ((n : ℝ)^(0.655 : ℝ))^2 :=
  ordinary_aux hn (BlockStopSize.size hn hm).1 (BlockStopSize.size hn hm).2.2.1 (by norm_num)

theorem early_displacement :
    2 * ((n : ℝ)^(0.5419 : ℝ) * (√(kappa n))^depth 2.057 m *
      1.629 * (m : ℝ)^(2.354225171 : ℝ)) ≤ (n : ℝ)^(0.655 : ℝ) :=
  displacement_aux hn (BlockStopSize.size hn hm).2.2.1 (BlockStopSize.path hn hm) (by norm_num)

theorem early :
    (n : ℝ)^(2*0.5419 : ℝ) * (m : ℝ) * 2^depth 2.057 m ≤ ((n : ℝ)^(0.655 : ℝ))^2 ∧
    2 * ((n : ℝ)^(0.5419 : ℝ) * (√(kappa n))^depth 2.057 m *
      1.629 * (m : ℝ)^(2.354225171 : ℝ)) ≤ (n : ℝ)^(0.655 : ℝ) :=
  ⟨early_ordinary hn hm, early_displacement hn hm⟩

end Six.BlockStopBudget
