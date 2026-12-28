import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial routing through a split

We use a disjoint union to index the prefix and suffix. The middle permutation fixes
the prescribed prefix pointwise. The left routes need not be independent. In particular,
using the very same route on both sides costs just one copy of its prefix errors.
See paper.tex 2393–2417 and 2634–2636.
-/

namespace Six.RouteSplit

open Finset
noncomputable section

variable {I J Ω : Type*} [Fintype I] [Fintype J] [DecidableEq Ω]

/-- Use a fixed pool to replace the suffix letters outside the next good set.
The last conclusion protects an extra letter that does not hit the pool. -/
theorem patch_suffix (x : J ↪ Ω) (U B : Finset Ω) (hB : B ⊆ U)
    (hsize : 2 * Fintype.card J ≤ B.card) :
    ∃ y : J ↪ Ω, (∀ j, y j ∈ U) ∧ (∀ j, x j ∈ U → y j = x j) ∧
      (∀ j, y j ≠ x j → y j ∈ B) ∧
      (∀ t, t ∉ B → (∀ j, t ≠ x j) → ∀ j, t ≠ y j) := by
  classical
  have h : Fintype.card J ≤ (B \ univ.image x).card := by
    apply le_trans _ (le_card_sdiff (univ.image x) B)
    rw [card_image_of_injective _ x.injective, card_univ]
    omega
  obtain ⟨r, hr⟩ := Function.Embedding.exists_of_card_le_finset h
  have good (j : J) : r j ∈ B ∧ r j ∉ univ.image x :=
    mem_sdiff.mp (hr ⟨j, rfl⟩)
  have ne (j k : J) : r j ≠ x k :=
    fun e => (good j).2 (mem_image.mpr ⟨k, mem_univ _, e.symm⟩)
  let f (j : J) := if x j ∈ U then x j else r j
  have hf : Function.Injective f := by
    intro j k hjk
    dsimp [f] at hjk
    split_ifs at hjk
    · exact x.injective hjk
    · exact ((ne k j) hjk.symm).elim
    · exact ((ne j k) hjk).elim
    · exact r.injective hjk
  refine ⟨⟨f, hf⟩, ?_, ?_, ?_, ?_⟩
  · intro j
    change f j ∈ U
    dsimp [f]
    split
    · assumption
    · exact hB (good j).1
  · exact fun j h => ite_eq_left h
  · intro j h
    change f j ≠ x j at h
    change f j ∈ B
    by_cases hj : x j ∈ U
    · exact (h (ite_eq_left hj)).elim
    · simpa [f, hj] using (good j).1
  · intro t ht h j
    change t ≠ f j
    dsimp [f]
    split
    · exact h j
    · exact fun e => ht (e.symm ▸ (good j).1)

def mistakes (x y : I → Ω) : ℕ :=
  (univ.filter (fun i => x i ≠ y i)).card

theorem mistakes_sum (x y : I ⊕ J → Ω) :
    mistakes x y = mistakes (x ∘ Sum.inl) (y ∘ Sum.inl) +
      mistakes (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  unfold mistakes
  simp only [card_filter, Fintype.sum_sum_type, Function.comp_apply]

theorem mistakes_tri (x y z : I → Ω) :
    mistakes x z ≤ mistakes x y + mistakes y z := by
  unfold mistakes
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> grind

theorem mistakes_perm (g : Equiv.Perm Ω) (x y : I → Ω) :
    mistakes (g ∘ x) (g ∘ y) = mistakes x y := by
  simp [mistakes, Function.comp_apply, g.injective.eq_iff]

theorem mistakes_symm (x y : I → Ω) : mistakes x y = mistakes y x := by
  unfold mistakes
  congr 1
  ext i
  simp [ne_comm]

/-- Lift a recorded bound on good indices to a bound on the number of errors. -/
theorem mistakes_of_agree {x y a b : I → Ω} (h : ∀ i, a i = b i → x i = y i) :
    mistakes x y ≤ mistakes a b := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hi).2 (h i he)⟩

def glue (u w v : Equiv.Perm Ω) : Equiv.Perm Ω := w⁻¹ * v * u

theorem glue_mistakes (u w v : Equiv.Perm Ω) (x y : I → Ω) :
    mistakes (glue u w v ∘ x) y = mistakes (v ∘ u ∘ x) (w ∘ y) := by
  rw [← mistakes_perm w (glue u w v ∘ x) y]
  congr 1
  ext i
  simp [glue]

theorem suffix_cost (u w v : Equiv.Perm Ω) (x y x' y' : J → Ω) :
    mistakes (glue u w v ∘ x) y ≤
      mistakes (u ∘ x) x' + mistakes (v ∘ x') y' + mistakes (w ∘ y) y' := by
  rw [glue_mistakes, mistakes_symm (w ∘ y) y']
  refine le_trans (mistakes_tri _ y' _) (Nat.add_le_add_right ?_ _)
  refine le_trans (mistakes_tri _ (v ∘ x') _) (Nat.add_le_add_right ?_ _)
  exact (mistakes_perm v (u ∘ x) x').le

/-- The two left routes may be completely correlated. -/
theorem split_cost (u w v : Equiv.Perm Ω) (x y : I ⊕ J → Ω)
    (p : I → Ω) (x' y' : J → Ω) (fix : ∀ i, v (p i) = p i) :
    mistakes (glue u w v ∘ x) y ≤
      (mistakes (u ∘ x ∘ Sum.inl) p + mistakes (w ∘ y ∘ Sum.inl) p) +
        (mistakes (u ∘ x ∘ Sum.inr) x' + mistakes (v ∘ x') y' +
          mistakes (w ∘ y ∘ Sum.inr) y') := by
  rw [mistakes_sum]
  refine Nat.add_le_add ?_ (suffix_cost u w v (x ∘ Sum.inr) (y ∘ Sum.inr) x' y')
  change mistakes (glue u w v ∘ x ∘ Sum.inl) (y ∘ Sum.inl) ≤ _
  rw [glue_mistakes, mistakes_symm (w ∘ y ∘ Sum.inl) p]
  refine le_trans (mistakes_tri _ p _) (Nat.add_le_add_right ?_ _)
  apply mistakes_of_agree
  intro i hi
  exact (congrArg v hi).trans (fix i)

/-- With identical endpoints and identical replacements the prefix and suffix
losses of the left route are each counted just once. -/
theorem return_cost (u v : Equiv.Perm Ω) (x : I ⊕ J → Ω) (p : I → Ω)
    (x' : J → Ω) (fix : ∀ i, v (p i) = p i) :
    mistakes (glue u u v ∘ x) x ≤ mistakes (u ∘ x ∘ Sum.inl) p +
      (mistakes (u ∘ x ∘ Sum.inr) x' + mistakes (v ∘ x') x') := by
  rw [glue_mistakes, mistakes_sum]
  apply Nat.add_le_add
  · apply mistakes_of_agree
    intro i hi
    exact (congrArg v hi).trans ((fix i).trans hi.symm)
  · unfold mistakes
    rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    simp only [Function.comp_apply]
    split_ifs <;> grind

end
end Six.RouteSplit
