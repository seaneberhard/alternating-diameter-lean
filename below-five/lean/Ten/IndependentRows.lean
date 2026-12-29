import Ten.CubeFill

/-!
# Independence of the pullbacks from harmonic rows

Choose a largest nonzero coefficient of a relation and take a cube on
its slot set. Only that summand survives the alternating sum.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {I X : Type*} [Fintype I] [Fintype X]

theorem independent_rows (f : ∀ S : Finset I, Row ↥S X)
    (large : 2 * Fintype.card I ≤ Fintype.card X)
    (hp : ∀ S, Pure (f S))
    (eq : ∀ x, ∑ S, pull S (f S) x = 0) : ∀ S, f S = 0 := by
  by_contra! h
  let A := univ.filter fun S => f S ≠ 0
  have hA : A.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image A Finset.card hA
  apply (mem_filter.mp hS).2
  have small : 2 * Fintype.card ↥S ≤ Fintype.card X := by
    rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_left 2 (card_le_univ S)).trans large
  refine zero_of_flat _ small (hp S) ?_
  intro v hv
  obtain ⟨u,hu,ht⟩ := fill S v hv large
  have e : ∑ T, alt (fun a => pull T (f T) (u a)) = 0 := by
    simp only [alt]
    rw [sum_comm]
    simp only [← mul_sum,eq,mul_zero,sum_const_zero]
  rw [sum_eq_single S] at e
  · simpa only [pull,hu] using e
  · intro T _ hT
    by_cases hz : f T = 0
    · simp [alt,pull,hz]
    have ns : ¬S ⊆ T := fun ht => hT (eq_of_subset_of_card_le ht
      (hmax T (mem_filter.mpr ⟨mem_univ _,hz⟩))).symm
    obtain ⟨i,hi,hj⟩ := not_subset.mp ns
    refine cancel (⟨i,hi⟩ : ↥S) _ fun a _ => congrArg (f T) (Function.Embedding.ext fun j => ?_)
    exact ht ⟨i,hi⟩ a j (fun e => hj (by rw [← (show j.val = i from e)]; exact j.property))
  · exact fun h => False.elim (h (mem_univ S))

end Ten.Harmonic

#print axioms Ten.Harmonic.independent_rows
