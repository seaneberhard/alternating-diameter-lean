import OpenCore

namespace Diameter250.Faster.Independent.RaisePrice

private theorem allocate {Z L A B W K M : ℝ} (hZ : 0 < Z) (hL : 0 < L)
    (hA : 0 < A) (hB : 0 < B) (hW : 0 < W) (hK : 0 < K) (hM : 0 < M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      Z * (L * (A * δ) + B / D) ≤ M / 2 ∧ W * (K * δ) ≤ ε := by
  let D := max 1 (Z * B / (M / 4))
  have hD : 1 ≤ D := le_max_left _ _
  have hcap : Z * (B / D) ≤ M / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hD), mul_comm (M / 4)]
    exact (div_le_iff₀ (by positivity : 0 < M / 4)).mp (le_max_right _ _)
  refine ⟨D, hD, ?_⟩
  intro ε hε
  let δ := min (M / 4 / (Z * L * A)) (ε / (W * K))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, ?_, ?_⟩
  · have hline : Z * (L * (A * δ)) ≤ M / 4 := by
      rw [← mul_assoc, ← mul_assoc, mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < Z * L * A)).mp (min_le_left _ _)
    rw [mul_add]
    linarith only [hcap, hline]
  · rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < W * K)).mp (min_le_right _ _)

/-- Fix the line cap before prescribing an accuracy for the new tensor.
The two terms of the mass loss get a quarter of the initial mass each. -/
theorem choose {L B M : ℝ} {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hL : 0 < L) (hB : 0 < B) (hM : 0 < M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      (↑(m*q) : ℝ) * (L * (L ^ (m - 1 - 1) * ((m - 1 : ℕ) : ℝ) * δ) +
        L ^ 2 * ((4 * L ^ 2) ^ (m - 1) + (L * B) ^ (m - 1)) / D) ≤ M / 2 ∧
      (2:ℝ) ^ (m*q) * (L ^ (m - 1) * m * δ) ≤ ε := by
  have hm' : 0 < m := by omega
  have hq' : 0 < q := by omega
  have hprev : 0 < m - 1 := by omega
  apply allocate <;> positivity

end Diameter250.Faster.Independent.RaisePrice
