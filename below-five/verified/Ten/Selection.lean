import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace Ten.Selection

/-!
# A dense subfamily with few distant neighbours

If too many pairs are far apart, keep just the distant neighbours of
one vector. The vectors chosen so far would eventually have a sum
whose squared norm is negative. The indices may repeat the same vector.
-/

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def far (S : Finset ι) (u : ι → E) (d : ℝ) (i : ι) : Finset ι :=
  S.filter fun j => d < ‖u i - u j‖ ^ 2

variable (A : Finset ι) (u : ι → E) (ε r c : ℝ)

lemma select_or_sum (hε : 0 < ε) (h1 : ε ≤ 1) (hr : ∀ i ∈ A, ‖u i‖ ^ 2 ≤ r)
    (n : ℕ) :
    ∃ S ⊆ A, ε ^ n * (A.card : ℝ) ≤ S.card ∧
     ((∀ i ∈ S, ((far S u (2*r+2*c) i).card : ℝ) ≤ ε * S.card) ∨
       ∃ w : E, ‖w‖ ^ 2 ≤ (n : ℝ) * r - c * n * (n-1 : ℝ) ∧
        ∀ j ∈ S, ⟪w, u j⟫ ≤ -c * n) := by
  induction n with
  | zero =>
    refine ⟨A, Finset.Subset.refl A, by simp, Or.inr ⟨0, ?_, ?_⟩⟩
    · simp
    · intro j _
      simp
  | succ n ih =>
    obtain ⟨S, hS, hm, hs⟩ := ih
    by_cases h : ∀ i ∈ S, ((far S u (2*r+2*c) i).card : ℝ) ≤ ε * S.card
    · refine ⟨S, hS, le_trans ?_ hm, Or.inl h⟩
      exact mul_le_mul_of_nonneg_right (by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) h1) (by positivity)
    obtain ⟨w,hw,hwS⟩ := hs.resolve_left h
    push Not at h
    obtain ⟨i,hi,hiS⟩ := h
    let T := far S u (2*r+2*c) i
    have hT : T ⊆ S := filter_subset _ _
    refine ⟨T, hT.trans hS, ?_, Or.inr ⟨w + u i, ?_, ?_⟩⟩
    · rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left hm hε.le).trans hiS.le
    · rw [norm_add_sq_real, Nat.cast_succ]
      linarith [hr i (hS hi),hwS i hi]
    · intro j hj
      have ht := (mem_filter.mp hj).2
      rw [norm_sub_sq_real] at ht
      rw [inner_add_left,Nat.cast_succ]
      linarith [hr i (hS hi), hr j (hS (hT hj)), hwS j (hT hj)]

theorem select (hε : 0 < ε) (h1 : ε ≤ 1) (hr : ∀ i ∈ A, ‖u i‖ ^ 2 ≤ r)
    (n : ℕ) (hn : 0 < n) (hc : r < c * (n - 1 : ℝ)) :
    ∃ S ⊆ A, ε ^ n * (A.card : ℝ) ≤ S.card ∧
     ∀ i ∈ S, ((far S u (2*r+2*c) i).card : ℝ) ≤ ε * S.card := by
  obtain ⟨S,hS,hm,hs⟩ := select_or_sum A u ε r c hε h1 hr n
  refine ⟨S,hS,hm,hs.resolve_right ?_⟩
  rintro ⟨w,hw,_⟩
  have hn' : 0 < (n : ℝ) := by positivity
  linarith [sq_nonneg ‖w‖,mul_lt_mul_of_pos_left hc hn']

/-- The concrete distance and the uniform ordered-pair count used in
Section 10. The statement applies to arbitrary finite index sets. -/
theorem shifted (hε : 0 < ε) (h1 : ε ≤ 1)
    (hr : ∀ i ∈ A, ‖u i‖ ^ 2 ≤ 1.0001) :
    ∃ S ⊆ A, ε ^ 2002 * (A.card : ℝ) ≤ S.card ∧
      (∑ i ∈ S, ((far S u (1.4149 ^ 2) i).card : ℝ)) ≤ ε * S.card ^ 2 := by
  obtain ⟨S,hS,hm,hs⟩ := select A u ε 1.0001 0.0005 hε h1 hr 2002
    (by norm_num) (by norm_num)
  refine ⟨S,hS,hm,?_⟩
  have h : ∀ i ∈ S, ((far S u (1.4149 ^ 2) i).card : ℝ) ≤ ε * S.card := by
    intro i hi
    refine le_trans ?_ (hs i hi)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,lt_trans (by norm_num) hj'⟩
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

#print axioms Ten.Selection.shifted
end Ten.Selection
