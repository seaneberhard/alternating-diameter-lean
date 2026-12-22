import Reduction.AgreeVary

/-! One uniform size threshold suffices even at the smallest allowed
agreement parameter. Indeed a² log n ≥ (log n)^(4/5). -/
noncomputable section
open Real
namespace Babai.Alt.Agreement

private lemma reaches {x y M : ℝ} (hx : 0 < x)
    (hy : (max M 1)^(x⁻¹) ≤ y) : M ≤ y^x := by
  have pos : 0 ≤ max M 1 := zero_le_one.trans (le_max_right _ _)
  have step := rpow_le_rpow (rpow_nonneg pos _) hy hx.le
  rw [rpow_inv_rpow pos hx.ne'] at step
  exact (le_max_left _ _).trans step

theorem fixed_eventually {x M : ℝ} (hx : 0 < x) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 4 ≤ n ∧ M ≤ (n:ℝ)^x := by
  refine ⟨max 4 ⌈(max M 1)^(x⁻¹)⌉₊, ?_⟩
  intro n hn
  obtain ⟨h,b⟩ := max_le_iff.mp hn
  exact ⟨h, reaches hx ((Nat.le_ceil _).trans (Nat.cast_le.mpr b))⟩

theorem variable_eventually (M : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ a : ℝ,
      (log (n:ℝ))^(-(1/10:ℝ)) ≤ a → a ≤ 1/100 →
      4 ≤ n ∧ 0 < a ∧ M ≤ a^2 * log (n:ℝ) ∧ M ≤ (n:ℝ)^(1/4:ℝ) := by
  obtain ⟨N, hN⟩ := fixed_eventually (M:=M) (by norm_num : (0:ℝ) < 1/4)
  let R := (max M 1)^((4/5:ℝ)⁻¹)
  refine ⟨max N ⌈exp R⌉₊, ?_⟩
  intro n hn a ha _
  obtain ⟨h,b⟩ := max_le_iff.mp hn
  obtain ⟨large,scale⟩ := hN n h
  have one : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have pos := log_pos one
  have size : R ≤ log (n:ℝ) := (le_log_iff_exp_le (by linarith : (0:ℝ) < n)).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr b))
  refine ⟨large, lt_of_lt_of_le (by positivity) ha, ?_, scale⟩
  calc
    M ≤ (log (n:ℝ))^(4/5:ℝ) := reaches (by norm_num) size
    _ = ((log (n:ℝ))^(-(1/10:ℝ)))^2 * log (n:ℝ) := by
      rw [← rpow_mul_natCast pos.le, ← rpow_add_one pos.ne']
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 2) pos.le

end Babai.Alt.Agreement
end
