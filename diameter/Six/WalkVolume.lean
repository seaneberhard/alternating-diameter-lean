import Six.WalkSigned
import Six.BlockNext

/-!
# Volume in the last four blocks

In paper.tex, lines 2742–2750, 2781–2784, 2828–2835 and 3244–3246, the four
values of the required volume are uniform within each block. All estimates
below use exact rational inequalities, with lower Taylor bounds for exp.
-/

open Real Set Six.WalkSigned

namespace Six.WalkVolume
noncomputable section

def factor (i : Fin 4) : ℝ := 3.05 * 112 * BlockNext.D i * √(BlockNext.d i : ℝ)
def margin : Fin 4 → ℝ := ![1.452, 1.170, 1.146, 1.127]

theorem factor_pos (i : Fin 4) : 0 < factor i := by
  have h := BlockNext.D_pos i
  have hd := BlockNext.d_pos i
  unfold factor
  positivity

theorem exponent_pos (i : Fin 4) : 0 < BlockNext.a i := by
  fin_cases i <;> norm_num [BlockNext.a]

private def poly (x : ℝ) := ∑ j ∈ Finset.range 8, x ^ j / (Nat.factorial j : ℝ)

private theorem poly_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly x := by
  unfold poly
  positivity

private theorem poly_exp {x : ℝ} (hx : 0 ≤ x) : poly x ≤ exp x :=
  sum_le_exp_of_nonneg hx 8

private theorem estimate {F a q r : ℝ} (n m : ℕ)
    (hF : 0 < F) (ha : 0 < a) (hr : 0 ≤ r)
    (hs : F ^ 2 ≤ ((2.7182818283 : ℝ) ^ n * poly r) ^ 2)
    (hm : (m : ℝ) ≤ 100 * a)
    (hz : 0 ≤ 2 - a * (n + r))
    (hnum : 6.652 * a * q <
      6 * 0.447 * (0.36787944116 ^ 2 * poly (2 - a * (n + r))) *
        (1 - (2.7182818283 ^ m)⁻¹)) :
    6.652 * a * q < 6 * 0.447 * exp (-a * log F) * (1 - exp (-100 * a)) := by
  have hl : log F ≤ n + r := by
    apply (log_le_iff_le_exp hF).2
    rw [show (n : ℝ) + r = n * (1 : ℝ) + r by ring, exp_add, exp_nat_mul]
    refine le_trans (le_of_sq_le_sq hs (mul_nonneg (by positivity) (poly_nn hr))) ?_
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n)
      (poly_exp hr) (poly_nn hr) (by positivity)
  have h₁ : 0.36787944116 ^ 2 * poly (2 - a * (n + r)) ≤ exp (-a * log F) := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_neg_one_gt_d9.le 2)
      (poly_exp hz) (poly_nn hz) (by positivity)
    rw [← exp_nat_mul, ← exp_add] at h
    apply h.trans
    apply exp_le_exp.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hl ha.le]
  have h₂ : 1 - (2.7182818283 ^ m)⁻¹ ≤ 1 - exp (-100 * a) := by
    have h : (2.7182818283 : ℝ) ^ m ≤ exp (100 * a) := by
      apply (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le m).trans
      rw [← exp_nat_mul, mul_one]
      exact exp_le_exp.mpr hm
    rw [neg_mul, exp_neg]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) h |>
      (by simpa only [one_div] using ·)) _
  have hn : 0 ≤ 1 - (2.7182818283 ^ m : ℝ)⁻¹ := by
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  exact hnum.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    h₂ hn (by positivity))

private def whole : Fin 4 → ℕ := ![10, 10, 8, 8]
private def remLog : Fin 4 → ℝ := ![0.968, 0.2057, 0.889, 0.276]
private def decay : Fin 4 → ℕ := ![9, 11, 12, 12]

/-- Coefficients in the line immediately after the displayed formula at 2833. -/
theorem coefficient (i : Fin 4) :
    6.652 * BlockNext.a i * margin i <
      6 * 0.447 * exp (-BlockNext.a i * log (factor i)) * (1 - exp (-100 * BlockNext.a i)) := by
  apply estimate (r := remLog i) (whole i) (decay i) (factor_pos i) (exponent_pos i)
  · fin_cases i <;> norm_num [remLog]
  · rw [factor, mul_pow, sq_sqrt (by positivity)]
    fin_cases i <;> norm_num [BlockNext.D, BlockNext.d, whole, remLog, poly,
      Finset.sum_range_succ, Nat.factorial]
  · fin_cases i <;> norm_num [decay, BlockNext.a]
  · fin_cases i <;> norm_num [whole, remLog, BlockNext.a]
  · fin_cases i <;> norm_num [BlockNext.a, margin, decay, whole, remLog, poly,
      Finset.sum_range_succ, Nat.factorial]

theorem slack (i : Fin 4) : BlockNext.nu i + 0.0001 + 0.0008 ≤ margin i := by
  fin_cases i <;> norm_num [BlockNext.nu, margin]


/-- The volume bound (2782–2784) for every final block. T denotes tⱼ log n.
The error budget includes the errors in both readings and the entropy bound. -/
theorem volume (i : Fin 4) {E C D : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hmc : Monotone C) (hnc : ∀ x, 0 ≤ C x)
    {T δ ε ζ θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    (herr : 100 * (ε + 6 * (ζ + δ)) + 12 * θ ≤ 0.004 * T)
    (hlist : ∀ x ∈ Icc (-100 : ℝ) 0,
      0.447 * T * exp (BlockNext.a i * (x - log (factor i))) - δ ≤ D x)
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0, 6 * D x ≤
      E (x + log (WalkIntegral.A 6)) - E x +
        ∑ j ∈ Finset.range 6, C (x + log (WalkIntegral.A j)) + ε)
    (hread : ∀ j < 6, ∀ x ∈ Icc (-100 : ℝ) 0, 2 * C (x + log (WalkIntegral.A j)) ≤
      C (x + log (b j)) + (E (x + log (long j)) - E (x + log (b j))) + ζ)
    (hshort : ∀ j < 6, ∀ x ∈ Icc (log (WalkIntegral.A j)) (log (b j)),
      C x ≤ E (x + log 2.46) - E x + θ) :
    (BlockNext.nu i + 0.0001) * T ≤ E (log 112) := by
  have ha := exponent_pos i
  have h := ahead_six hm hn hmc hnc ha hθ (D := D) (δ := δ)
    (p := 0.447 * T * exp (-BlockNext.a i * log (factor i))) (by
      intro x hx
      refine le_trans (le_of_eq ?_) (hlist x hx)
      rw [mul_assoc (0.447 * T), ← exp_add,
        show -BlockNext.a i * log (factor i) + BlockNext.a i * x =
          BlockNext.a i * (x - log (factor i)) by ring]) hstab hread hshort
  have lower : 6.652 * margin i * T <
      6 * (0.447 * T * exp (-BlockNext.a i * log (factor i))) *
        (1 - exp (-100 * BlockNext.a i)) / BlockNext.a i := by
    apply (lt_div_iff₀ ha).2
    linarith only [mul_lt_mul_of_pos_right (coefficient i) hT]
  linarith only [lower.trans_le h, herr, mul_le_mul_of_nonneg_right (slack i) hT.le, hT]

end
end Six.WalkVolume
