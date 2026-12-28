import Six.BlockRatio

/-!
An analytic check of the grid inequality in paper.tex 2824–2832.
Write k = 2m and z = 333k/(d y²). After logarithms the required bound
reduces to a concave quadratic on a fixed interval.
-/

namespace Six.BlockScore

open Real BlockNext BlockCap BlockRatio
noncomputable section

private def quad (D b z : ℝ) :=
  ((D + b + 0.112) * z - b * 15.609375) * (35.45 - z) - z

private theorem endpoints {D b l h z : ℝ} (hlh : l < h) (hlz : l ≤ z) (hzh : z ≤ h)
    (hc : 0 ≤ D + b + 0.112) (hl : 0 ≤ quad D b l) (hh : 0 ≤ quad D b h) :
    0 ≤ quad D b z := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlh)
  rw [mul_zero]
  have hw := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hlz))
    (mul_nonneg (sub_nonneg.mpr hzh) (sub_nonneg.mpr hlh.le))
  calc
    _ ≤ (h-z) * quad D b l + (z-l) * quad D b h +
        (D + b + 0.112) * (z-l) * ((h-z) * (h-l)) :=
      add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hzh) hl)
        (mul_nonneg (sub_nonneg.mpr hlz) hh)) hw
    _ = _ := by unfold quad; ring

def logUpper : Fin 4 → ℝ := ![6.93148, 2.77259, 2.07945, 1.79176]
def lossUpper : Fin 4 → ℝ := ![6.93148, 2.77259, 2.07945, 1.38630]

def charge (i j : Fin 4) (k : ℕ) : ℝ :=
  if k = 4 then 0.0054 else max 0 (B i - a j / 2) * lossUpper i

def base (i j : Fin 4) (k : ℕ) : ℝ :=
  a j / 2 * (-0.86305 + 2 * scaleLower i - logUpper i) - charge i j k

private theorem table {i j : Fin 4} (hij : i ≤ j) {k : ℕ} (hdk : d i ≤ k)
    (hk : k = 4 ∨ 6 ≤ k) :
    0 ≤ base i j k + a j / 2 + 0.112 ∧
    0 ≤ quad (base i j k) (a j / 2) (if k = 4 then 13.32 else 14.27) ∧
    0 ≤ quad (base i j k) (a j / 2) 20.8125 := by
  rcases hk with rfl | hk
  · have hi : i = 3 := by
      fin_cases i <;> first | rfl | norm_num [d] at hdk
    subst i
    have hj : j = 3 := by omega
    subst j
    norm_num [quad, base, charge, scaleLower, logUpper, a]
  have h4 : k ≠ 4 := by omega
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | norm_num [quad, base, charge, scaleLower, logUpper, lossUpper, a, B, h4, max_def]

theorem score {i j : Fin 4} (hij : i ≤ j) {k : ℕ} (hdk : d i ≤ k)
    (hk : k = 4 ∨ 6 ≤ k) {z : ℝ}
    (hl : 16.65 * (k : ℝ) / ((k : ℝ) + 1) ≤ z) (hu : z ≤ 20.8125) :
    -0.112 ≤ base i j k + a j / 2 * (1 - 15.609375 / z) - 1 / (35.45 - z) := by
  have hlo : (if k = 4 then 13.32 else 14.27) ≤ z := by
    apply le_trans _ hl
    rw [le_div_iff₀ (by positivity)]
    rcases hk with rfl | hk'
    · norm_num
    have h4 : k ≠ 4 := by omega
    simp only [h4, ↓reduceIte]
    linarith only [show (6 : ℝ) ≤ k by exact_mod_cast hk']
  obtain ⟨c, l, h⟩ := table hij hdk hk
  have hs := endpoints (by split <;> norm_num) hlo hu c l h
  have hz : 0 < z := lt_of_lt_of_le (by split <;> norm_num) hlo
  have h35 : 0 < 35.45 - z := by linarith only [hu]
  unfold quad at hs
  field_simp
  linarith only [hs]

theorem log_prob {p : ℝ} (hp : 15 ≤ p) :
    -(1 / (p - 0.55)) ≤ log (1 - 1/p) := by
  have h1 : 0 < p := by linarith
  have h2 : 0 < p-1 := by linarith
  have h3 : 0 < p-0.55 := by linarith
  have hi := (le_div_iff₀ h2).2 (show 1 * (p-1) ≤ p by linarith)
  have hh := (Real.self_le_sinh_iff.2 (Real.log_nonneg hi)).trans
    (Real.sinh_log (div_pos h1 h2)).le
  rw [inv_div, Real.log_div h1.ne' h2.ne'] at hh
  rw [show 1 - 1/p = (p-1)/p by field_simp, Real.log_div h2.ne' h1.ne']
  have hx : (p/(p-1) - (p-1)/p)/2 ≤ 1 / (p-0.55) := by
    field_simp
    linarith only [hp]
  linarith only [hx, hh]

theorem log_goal : log (0.447 / 0.49999) < -0.112 := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (0.447 / 0.49999 : ℝ) / (2^3 / 3^2) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (x := 2^3)
    (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num at h ⊢
  linarith only [h, Real.log_two_lt_d9, Real.log_three_gt_d9]

end
end Six.BlockScore
