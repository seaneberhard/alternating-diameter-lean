import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Selecting prediction words

The indices in A stand for elements of the displacement ball. U i is
the orthogonal operator corresponding to the inverse of that element.
C is their self-adjoint average. We work with finite sums throughout.
The selected set is independent of the tuple and its representatives.
-/

open Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten.ListVariance

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Finset I) (U : I → E →ₗᵢ[ℝ] E) (C : E →ₗ[ℝ] E)
  (x : E) (r : ℝ)

def drift (z : E) : E := z - C (C z)
def energy (z : E) : ℝ := ‖z‖ ^ 2 - ‖C z‖ ^ 2

def good : Finset I :=
  A.filter fun i => ⟪drift C x, U i x - x⟫ ≤ r ^ 2 / 10000

/-- The scalar comparison for the full ball, with no sign constraint. -/
theorem unrestricted_scalar (a b t : ℝ) (ht : 0 ≤ t) :
    t * (2-t) * (a+b)^2 ≤ 2.5*t*a^2 + 1.91*b^2 := by
  have det : 0 ≤ 2.5 * (t - 0.618)^2 + (0.00019 : ℝ) := by positivity
  have h : 0 ≤ (t + 0.5) * (2.5*t*a^2 + 1.91*b^2 - t*(2-t)*(a+b)^2) := by
    rw [show (t + 0.5) * (2.5*t*a^2 + 1.91*b^2 - t*(2-t)*(a+b)^2) =
        t*((t+0.5)*a-(2-t)*b)^2 + (2.5*(t-0.618)^2+0.00019)*b^2 by ring]
    exact add_nonneg (mul_nonneg ht (sq_nonneg _)) (mul_nonneg det (sq_nonneg _))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

/-- The mean square distance to a fixed centre. -/
theorem variance (z m w : E) (hm : ∑ i ∈ A, U i z = (A.card : ℝ) • m) :
    ∑ i ∈ A, ‖U i z - w‖^2 =
      (A.card : ℝ) * (‖z‖^2 + ‖w‖^2 - 2 * ⟪m,w⟫) := by
  simp only [norm_sub_sq_real, LinearIsometry.norm_map, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, ← mul_sum, ← sum_inner, hm, real_inner_smul_left]
  ring

theorem expansion (z : E) (hs : ∀ a b, ⟪C a,b⟫ = ⟪a,C b⟫) :
    energy C z = energy C x + energy C (z-x) + 2 * ⟪drift C x,z-x⟫ := by
  simp only [energy,drift,map_sub,norm_sub_sq_real,inner_sub_left,
    inner_sub_right,real_inner_self_eq_norm_sq,hs (C x)]
  rw [real_inner_comm x z,real_inner_comm (C x) (C z)]
  ring

theorem base_bounds (hc : ∀ y, ‖C y‖ ≤ ‖y‖)
    (hs : ∀ a b, ⟪C a,b⟫ = ⟪a,C b⟫) :
    ‖drift C x‖^2 ≤ energy C x ∧ ⟪drift C x,C x-x⟫ ≤ 0 := by
  have hv : ‖C (C x)‖ ^ 2 ≤ ‖C x‖ ^ 2 := by gcongr; exact hc _
  have ht : ‖C (x-C x)‖ ^ 2 ≤ ‖x-C x‖ ^ 2 := by gcongr; exact hc _
  constructor
  · rw [drift,energy,norm_sub_sq_real,← hs x (C x),real_inner_self_eq_norm_sq]
    linarith
  · have hh := sq_nonneg ‖(x-C x) + C (x-C x)‖
    rw [norm_add_sq_real] at hh
    have h0 : drift C x = (x-C x) + C (x-C x) := by
      simp only [drift,map_sub]; abel
    rw [h0,← neg_sub x (C x),inner_neg_right,inner_add_left,
       real_inner_self_eq_norm_sq,real_inner_comm (x-C x)]
    linarith

theorem ball (hA : A.Nonempty)
    (hme : ∀ z, ∑ i ∈ A, U i z = (A.card : ℝ) • C z)
    (hr : ∀ i ∈ A, ‖U i x - x‖ ≤ r) :
    energy C x ≤ r^2 := by
  have h : ∑ i ∈ A, ‖U i x - x‖^2 ≤ ∑ _i ∈ A, r^2 := by
    apply sum_le_sum
    intro i hi
    gcongr
    exact hr i hi
  rw [variance A U x (C x) x (hme x),sum_const,nsmul_eq_mul] at h
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have h1 := le_of_mul_le_mul_left h hc
  have h2 := sq_nonneg ‖C x-x‖
  rw [norm_sub_sq_real] at h2
  unfold energy
  linarith

/-- The sign of the cross term on average, with the term expanded
at the image of the mean. -/
theorem signed_sum (z v : E) (h : ∑ i ∈ A, U i x = (A.card : ℝ) • v) :
    ∑ i ∈ A, ⟪z, U i x - x⟫ = (A.card : ℝ) * ⟪z,v-x⟫ := by
  rw [← inner_sum,sum_sub_distrib,h,sum_const,← Nat.cast_smul_eq_nsmul ℝ]
  rw [← smul_sub,real_inner_smul_right]

/-- A single set, of relative size at least 1/10001, works for
all choices of the tuple. -/
theorem size (hA : A.Nonempty) (hrp : 0 < r)
    (hme : ∀ z, ∑ i ∈ A, U i z = (A.card : ℝ) • C z)
    (hc : ∀ y, ‖C y‖ ≤ ‖y‖)
    (hs : ∀ a b, ⟪C a,b⟫ = ⟪a,C b⟫)
    (hr : ∀ i ∈ A, ‖U i x - x‖ ≤ r) :
    (A.card : ℝ) ≤ 10001 * (good A U C x r).card := by
  obtain ⟨hD,hμ⟩ := base_bounds C x hc hs
  have hd : ‖drift C x‖ ≤ r := by
    nlinarith [ball A U C x r hA hme hr, norm_nonneg (drift C x)]
  have hsum := signed_sum A U x (drift C x) (C x) (hme x)
  have ht : ∑ i ∈ A, ⟪drift C x, U i x - x⟫ ≤ 0 := by
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hμ
  have hfloor : (∑ i ∈ A, (r^2 - (if ⟪drift C x,U i x-x⟫ ≤ r^2 / 10000
          then 10001 * r^2 else 0))) ≤ ∑ i ∈ A, 10000 * ⟪drift C x,U i x-x⟫ := by
    apply sum_le_sum
    intro i hi
    have hlow := (abs_le.mp (abs_real_inner_le_norm (drift C x) (U i x-x))).1
    have hp : ‖drift C x‖ * ‖U i x-x‖ ≤ r * r := by gcongr; exact hr i hi
    split <;> linarith
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_sum] at hfloor
  unfold good
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hrp)
  linarith

/-- Every nonempty subset of the selected words has a mean at which
the variance on the full ball is controlled by the bias of that subset. -/
theorem selected (hA : A.Nonempty)
    (hme : ∀ z, ∑ i ∈ A, U i z = (A.card : ℝ) • C z)
    (hs : ∀ a b, ⟪C a,b⟫ = ⟪a,C b⟫)
    (hr : ∀ i ∈ A, ‖U i x - x‖ ≤ r)
    (S : Finset I) (hS : S.Nonempty) (hsub : S ⊆ good A U C x r)
    (η : E) (hη : ∑ i ∈ S, U i x = (S.card : ℝ) • η) :
    energy C η ≤ 1.0002 * r^2 + ‖η-x‖^2 := by
  have h : (∑ i ∈ S, ⟪drift C x,U i x-x⟫) ≤ ∑ _i ∈ S, r^2/10000 := by
    apply sum_le_sum
    intro i hi
    exact (mem_filter.mp (hsub hi)).2
  rw [signed_sum S U x (drift C x) η hη,sum_const,nsmul_eq_mul] at h
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have h1 := le_of_mul_le_mul_left h hn
  have h2 := ball A U C x r hA hme hr
  rw [expansion C x η hs]
  unfold energy
  unfold energy at h2
  linarith [sq_nonneg ‖C (η-x)‖]

/-- The two variances entering the stabilizer recursion add to at most
2.0002 times r squared. The integer masses clear the two denominators. -/
theorem combined (hA : A.Nonempty)
    (hme : ∀ z, ∑ i ∈ A, U i z = (A.card : ℝ) • C z)
    (hs : ∀ a b, ⟪C a,b⟫ = ⟪a,C b⟫)
    (hr : ∀ i ∈ A, ‖U i x - x‖ ≤ r)
    (S : Finset I) (hS : S.Nonempty) (hsub : S ⊆ good A U C x r)
    (η : E) (hη : ∑ i ∈ S, U i x = (S.card : ℝ) • η) :
    (S.card : ℝ) * ∑ i ∈ A, ‖U i η - C η‖^2 +
      (A.card : ℝ) * ∑ i ∈ S, ‖U i x - η‖^2 ≤
      (A.card : ℝ) * S.card * (2.0002 * r^2) := by
  have hc := selected A U C x r hA hme hs hr S hS hsub η hη
  have h : ∑ i ∈ S, ‖U i x - x‖^2 ≤ ∑ _i ∈ S, r^2 := by
    apply sum_le_sum
    intro i hi
    gcongr
    exact hr i (mem_filter.mp (hsub hi)).1
  rw [variance S U x η x hη,sum_const,nsmul_eq_mul] at h
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have h1 := le_of_mul_le_mul_left h hn
  rw [variance A U η (C η) (C η) (hme η), variance S U x η η hη,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real,energy] at hc
  have h2 : ‖η‖^2 + ‖C η‖^2 - 2 * ‖C η‖^2 +
      (‖x‖^2 + ‖η‖^2 - 2 * ‖η‖^2) ≤ 2.0002 * r^2 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ (A.card : ℝ) * S.card by positivity)
  linarith only [h3]

/-- The recurrence does not magnify the variance term by more than
one unit after dividing by the leading geometric factor. -/
theorem iterate (w v : ℝ) (hv : 0 ≤ v) (s : ℕ → ℝ)
    (h₀ : s 0 ≤ 2.001 * w)
    (hs : ∀ j, s (j+1) ≤ 2.001 * (s j + v)) (j : ℕ) :
    s j + 2*v ≤ 2.001 ^ (j+1) * (w+v) := by
  induction j with
  | zero =>
    rw [pow_one]
    linarith
  | succ j ih =>
    rw [pow_succ]
    linarith [hs j]

end Ten.ListVariance

