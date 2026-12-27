import OpenCore
import Mathlib.Algebra.Order.Chebyshev

/-!
In the repeated-grid proof, use the following after composing two copies of
the thresholded array through coordinate c. Each input has at most A / τ
possible middle letters. Each such letter contributes at most A / τ final
letters. The square root preserves vanishing outside their union.
With τ = n^(β-1), the ratio bounding the constant projection is A² n^(1-2β).
Only the output-line bound is used here.
-/

noncomputable section
open Finset
namespace Diameter250.Faster.Independent.JoinSparsity
open Diameter250.Faster.Independent.Core

variable {n : ℕ} {P : Type} {X : Arr P n} {A τ : ℝ}

/-- The possible letters after one threshold test. -/
def active (X : Arr P n) (τ : ℝ) (z : Input P n) : Finset (Fin n) :=
  univ.filter fun i => τ < X z i ^ 2

theorem card_active (hX : ∀ z, ∑ i, X z i ^ 2 ≤ A) (ht : 0 < τ) (z : Input P n) :
    ((active X τ z).card : ℝ) ≤ A / τ := by
  apply (le_div_iff₀ ht).mpr
  calc
    _ = ∑ _i ∈ active X τ z, τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ active X τ z, X z i ^ 2 :=
      sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ ∑ i, X z i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ ≤ A := hX z

theorem ker_zero {z : Input P n} {i : Fin n} (hi : i ∉ active X τ z) :
    ker X τ z i = 0 := by
  have h : X z i ^ 2 ≤ τ := le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  exact max_eq_left (sub_nonpos.mpr h)

/-- For any column, Cauchy on a covering set of its support. -/
theorem sparse_column (f : Fin n → ℝ) (s : Finset (Fin n))
    (hs : ∀ i ∉ s, f i = 0) (b : ℝ) (hb : (s.card : ℝ) ≤ b) :
    (∑ i, f i)^2 ≤ b * ∑ i, f i ^ 2 := by
  have h : ∑ i ∈ s, f i = ∑ i, f i :=
    sum_subset (subset_univ _) fun i _ hi => hs i hi
  rw [← h]
  apply (sq_sum_le_card_mul_sum_sq (s := s) (f := f)).trans
  exact mul_le_mul hb
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans hb)

variable [DecidableEq P]

/-- Covering set of endpoints of two successive threshold tests. -/
def outputs (c : P) (X : Arr P n) (τ : ℝ) (z : Input (Branch c) n) : Finset (Fin n) :=
  (active X τ (z ∘ Sum.inl)).biUnion fun a => active X τ (fill c a (z ∘ Sum.inr))

theorem card_outputs (c : P) (hX : ∀ z, ∑ i, X z i ^ 2 ≤ A)
    (ht : 0 < τ) (hA : 0 ≤ A) (z : Input (Branch c) n) :
    ((outputs c X τ z).card : ℝ) ≤ (A / τ)^2 := by
  let s := active X τ (z ∘ Sum.inl)
  let t := fun a => active X τ (fill c a (z ∘ Sum.inr))
  calc
    _ ≤ ((∑ a ∈ s, (t a).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ a ∈ s, ((t a).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _a ∈ s, A / τ := sum_le_sum fun a _ => card_active hX ht (fill c a (z ∘ Sum.inr))
    _ = (s.card : ℝ) * (A / τ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (A / τ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (card_active hX ht (z ∘ Sum.inl)) (div_nonneg hA ht.le)

theorem more_zero (c : P) (z : Input (Branch c) n) (i : Fin n)
    (hi : i ∉ outputs c X τ z) : more c X τ z i = 0 := by
  unfold more joint
  rw [sum_eq_zero, Real.sqrt_zero]
  intro a _
  by_cases ha : a ∈ active X τ (z ∘ Sum.inl)
  · have h : i ∉ active X τ (fill c a (z ∘ Sum.inr)) :=
      fun h => hi (mem_biUnion.mpr ⟨a, ha, h⟩)
    rw [ker_zero h, mul_zero]
  · rw [ker_zero ha, zero_mul]

variable [Fintype P] [NeZero n]

theorem centre_more_of_rows (c : P) (hX : ∀ z, ∑ i, X z i ^ 2 ≤ A)
    (ht : 0 < τ) (hA : 0 ≤ A) :
    centre (more c X τ) ≤ (A / τ)^2 / (n : ℝ) * mass (more c X τ) := by
  rw [centre, mass, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun z => ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sparse_column (more c X τ z) (outputs c X τ z)
    (more_zero c z) _ (card_outputs c hX ht hA z)

theorem centre_more (c : P) (hX : lines X A) (ht : 0 < τ) (hA : 0 ≤ A) :
    centre (more c X τ) ≤ (A / τ)^2 / (n : ℝ) * mass (more c X τ) :=
  centre_more_of_rows c hX.1 ht hA


end Diameter250.Faster.Independent.JoinSparsity
end
