import Reduction.ReadPositive

/-! Section 10. For a positive combination of containment tests the whole
coefficient mass on the allowed positions is K P. -/
open Finset
namespace Babai.Alt.Reading

theorem positive_cutoff {p : ℕ} {Ω : Type} [Fintype Ω]
    (P : Finset (Fin p)) (S : Ω → Finset (Fin p)) (a : Ω → ℝ)
    (K : Finset (Fin p) → ℝ) (M ε r : ℝ) (b : ℕ) (pos : Positive K)
    (support : ∀ x, S x ⊆ P) (bounded : ∀ A ⊆ P, |K A| ≤ M)
    (low : ∀ A ⊆ P, A.card ≤ b → |∑ x, if A ⊆ S x then a x else 0| ≤ ε)
    (tail : ∀ A ⊆ P, A.card = b → (∑ x, if A ⊆ S x then |a x| else 0) ≤ r) :
    |∑ x, a x * K (S x)| ≤ M * max ε r := by
  have tests : ∀ A ⊆ P, |∑ x, if A ⊆ S x then a x else 0| ≤ max ε r := by
    intro A h
    rcases le_or_gt A.card b with small | large
    · exact (low A h small).trans (le_max_left _ _)
    obtain ⟨D, hd, eq⟩ := exists_subset_card_eq large.le
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      ((tail D (hd.trans h) eq).trans (le_max_right _ _)))
    apply sum_le_sum
    intro x _
    by_cases hx : A ⊆ S x
    · simp [hx, hd.trans hx]
    · by_cases hdx : D ⊆ S x <;> simp [hx, hdx]
  have nn : 0 ≤ max ε r := (abs_nonneg _).trans (tests ∅ (empty_subset _))
  obtain ⟨T, inst, C, D, hc, dec⟩ := pos
  let _ : Fintype T := inst
  calc
    |∑ x, a x * K (S x)| =
        |∑ t : T, C t * ∑ x, if D t ⊆ S x then a x else 0| := by
      congr 1
      simp only [dec, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro x _
      by_cases h : D t ⊆ S x <;> simp [h, mul_comm]
    _ ≤ ∑ t : T, (if D t ⊆ P then C t else 0) * max ε r := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro t _
      by_cases h : D t ⊆ P
      · simp only [h, ↓reduceIte, abs_mul, abs_of_nonneg (hc t)]
        exact mul_le_mul_of_nonneg_left (tests _ h) (hc t)
      · have e (x : Ω) : ¬ D t ⊆ S x := fun hx => h (hx.trans (support x))
        simp [e, h]
    _ ≤ M * max ε r := by
      rw [← sum_mul, ← dec P]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (bounded P (by simp))) nn

end Babai.Alt.Reading
