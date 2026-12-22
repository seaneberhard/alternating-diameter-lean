import Reduction.AgreeBase

open Finset
namespace Babai.Alt.Agreement
variable {L G : ℝ}

/-- Charge at most L to each array and at most G exceptional arrays to each record. -/
theorem count_score {X K : Type} [DecidableEq K] (T : Finset X) (U : Finset K)
    (key : X → K) (f : X → ℝ) {b : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ b)
    (code : ∀ y ∈ T, key y ∈ U) (top : ∀ y ∈ T, f y ≤ b)
    (small : ∀ z ∈ U, ((T.filter fun y => key y = z ∧ L < f y).card:ℝ) ≤ G) :
    ∑ y ∈ T, f y ≤ (T.card:ℝ)*L + (U.card:ℝ)*G*b := by
  have count : ∑ y ∈ T, bit (L < f y) ≤ (U.card:ℝ)*G := by
    rw [← sum_fiberwise_of_maps_to code (fun y => bit (L < f y))]
    have each (z : K) (hz : z ∈ U) : ∑ y ∈ T with key y = z, bit (L < f y) ≤ G := by
      rw [bit_sum,filter_filter]
      exact small z hz
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum each
  have charge (y : X) (hy : y ∈ T) : f y ≤ L + bit (L < f y)*b := by
    by_cases h : L < f y
    · rw [bit_yes h,one_mul]
      exact (top y hy).trans (le_add_of_nonneg_left hl)
    rw [bit_no h,zero_mul,add_zero]
    exact le_of_not_gt h
  refine (sum_le_sum charge).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right count hb)

end Babai.Alt.Agreement
