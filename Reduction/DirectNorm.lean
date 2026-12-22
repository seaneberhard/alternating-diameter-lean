import Reduction.DirectBase

/-! Euclidean operator norm in the same counting measure as the Gram estimate. -/

noncomputable section
open Finset Real
namespace Babai.Alt.Direct

variable {n q : ℕ}

/-- Absolute bilinear values on the two Euclidean unit balls. -/
def gramValues (C : Tuples n q × Tuples n q → ℝ) : Set ℝ :=
  {r | ∃ x y : Tuples n q → ℝ, energy x ≤ 1 ∧ energy y ≤ 1 ∧
    r = |pairing C (fun z => x z.1 * y z.2)|}

/-- The Euclidean operator norm, defined also when the tuple space is empty. -/
def gramNorm (C : Tuples n q × Tuples n q → ℝ) : ℝ := sSup (gramValues C)

private lemma zero_value (C : Tuples n q × Tuples n q → ℝ) : 0 ∈ gramValues C := by
  exact ⟨0, 0, by simp [energy], by simp [energy], by simp [pairing]⟩

private lemma values_le (C : Tuples n q × Tuples n q → ℝ) :
    ∀ r ∈ gramValues C, r ≤ √(energy C) := by
  rintro _ ⟨x, y, hx, hy, rfl⟩
  have prod : energy (fun z : Tuples n q × Tuples n q => x z.1 * y z.2) =
      energy x * energy y := by
    unfold energy
    rw [Fintype.sum_prod_type, sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_pow _ _ _
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine (pairing_sq _ _).trans (mul_le_of_le_one_right (energy_nonneg _) ?_)
  rw [prod]
  exact (mul_le_of_le_one_right (energy_nonneg _) hy).trans hx

theorem le_gramNorm (C : Tuples n q × Tuples n q → ℝ)
    {x y : Tuples n q → ℝ} (hx : energy x ≤ 1) (hy : energy y ≤ 1) :
    |pairing C (fun z => x z.1 * y z.2)| ≤ gramNorm C :=
  le_csSup ⟨_, values_le C⟩ ⟨x, y, hx, hy, rfl⟩

theorem gramNorm_nonneg (C : Tuples n q × Tuples n q → ℝ) : 0 ≤ gramNorm C :=
  le_csSup ⟨_, values_le C⟩ (zero_value C)

/-- The square of the Euclidean operator norm is at most the sum of
the squares of all entries. No symmetry assumption is needed. -/
theorem gramNorm_sq (C : Tuples n q × Tuples n q → ℝ) : (gramNorm C)^2 ≤ energy C := by
  have h : gramNorm C ≤ √(energy C) := csSup_le ⟨0, zero_value C⟩ (values_le C)
  exact (pow_le_pow_left₀ (gramNorm_nonneg C) h 2).trans_eq
    (Real.sq_sqrt (energy_nonneg C))

end Babai.Alt.Direct
end

