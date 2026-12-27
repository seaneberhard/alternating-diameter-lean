import OpenCore

/-! The two power scales in the common-output construction. -/
noncomputable section
namespace Diameter250.Faster.Independent.RaiseScale

/-- The upper clipping threshold gives exactly the diagonal moment allowance. -/
theorem top {m n : ℕ} (hm : 2 ≤ m) (B : ℝ) :
    (B * (n : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ))) ^ (m - 1) ≤ B ^ (m - 1) * n := by
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by omega : m - 1 ≠ 0)]

/-- A single lower cutoff coefficient controls the centre for every alphabet size. -/
theorem choose {m : ℕ} {L D ε : ℝ} (hm : 2 ≤ m) (hL : 0 < L) (hD : 0 < D) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, NeZero n →
      D * ((n : ℝ) * (L / (t * (n : ℝ) ^ (1 / (m : ℝ)))) ^ m) ≤ ε := by
  have hm0 : m ≠ 0 := by omega
  let t := (D * L ^ m / ε) ^ ((m : ℝ)⁻¹)
  have ht : t ^ m = D * L ^ m / ε := Real.rpow_inv_natCast_pow (by positivity) hm0
  refine ⟨t, by unfold t; positivity, ?_⟩
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.out
  rw [div_pow, mul_pow, ht, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hm0]
  apply le_of_eq
  field_simp

end Diameter250.Faster.Independent.RaiseScale
end
