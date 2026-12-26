import Reduction.Records

/-! §6. Only successful words are grouped by their observed label.
The sum of squared pairings is taken over the entire record fibre. -/

noncomputable section
open Finset
namespace Babai

variable {G X Y : Type*} [Fintype Y] {H J : Finset G} {Z : G → Y → ℝ} {a : ℝ}

private lemma gram_cs (s : Finset G) (f : G → ℝ) :
    (∑ x ∈ s, f x)^2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

private lemma gram_sum_left (J : Finset G) (Z : G → Y → ℝ) (t : Y → ℝ) :
    pairing (fun i => ∑ x ∈ J, Z x i) t = ∑ x ∈ J, pairing (Z x) t := by
  unfold pairing
  simp only [sum_mul]
  rw [sum_comm]

private lemma gram_sum_right (J : Finset G) (Z : G → Y → ℝ) (t : Y → ℝ) :
    pairing t (fun i => ∑ x ∈ J, Z x i) = ∑ x ∈ J, pairing t (Z x) := by
  unfold pairing
  simp only [mul_sum]
  rw [sum_comm]

private lemma gram_scaled (s : ℝ) (f t : Y → ℝ) :
    pairing f (fun i => s * t i) = s * pairing f t := by
  unfold pairing
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Complete the square on a single class and apply Cauchy–Schwarz to its pairs. -/
private lemma gram_class (J : Finset G) (Z : G → Y → ℝ) (t : Y → ℝ) :
    ∑ x ∈ J, gain (Z x) t ≤
      Real.sqrt (∑ x ∈ J, ∑ y ∈ J, pairing (Z x) (Z y) ^ 2) := by
  by_cases h : J.Nonempty
  · have m : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    apply le_of_mul_le_mul_left _ m
    have bound := gain_le (fun i => ∑ x ∈ J, Z x i) (fun i => (J.card : ℝ) * t i)
    rw [gain, gram_scaled, gram_sum_left, energy_scale,
      ← pairing_self (fun i => ∑ x ∈ J, Z x i), gram_sum_left] at bound
    simp_rw [gram_sum_right] at bound
    refine le_trans (le_of_eq_of_le ?_ bound) ?_
    · unfold gain
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring
    · have cs := gram_cs (J ×ˢ J) (fun z => pairing (Z z.1) (Z z.2))
      simp only [sum_product, card_product, Nat.cast_mul] at cs
      apply le_of_sq_le_sq _ (mul_nonneg m.le (Real.sqrt_nonneg _))
      have nonneg : 0 ≤ ∑ x ∈ J, ∑ y ∈ J, pairing (Z x) (Z y) ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      rw [mul_pow, Real.sq_sqrt nonneg, sq (J.card : ℝ)]
      exact cs
  rw [not_nonempty_iff_eq_empty.mp h]
  simp

/-- The number of successful labels enters under the square root.
There is no lower bound on the proportion of successes in this fibre. -/
theorem gram_lists [DecidableEq X] (sub : J ⊆ H) (obs : G → X)
    (cost : ((J.image obs).card : ℝ) ≤ a) (t : X → Y → ℝ) :
    ∑ x ∈ J, gain (Z x) (t (obs x)) ≤
      Real.sqrt (a * (∑ x ∈ H, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2)) := by
  let F (u : X) := J.filter (fun x => obs x = u)
  let mass (u : X) := ∑ x ∈ F u, ∑ y ∈ F u, pairing (Z x) (Z y) ^ 2
  have pos (u : X) : 0 ≤ mass u :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have code (x : G) (hx : x ∈ J) : obs x ∈ J.image obs := mem_image_of_mem obs hx
  have total : ∑ u ∈ J.image obs, mass u ≤
      ∑ x ∈ H, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2 := by
    calc
      _ ≤ ∑ u ∈ J.image obs, ∑ x ∈ F u, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2 := by
        refine sum_le_sum fun u _ => sum_le_sum fun x _ => ?_
        exact sum_le_sum_of_subset_of_nonneg
          ((filter_subset (fun y => obs y = u) J).trans sub) (fun _ _ _ => sq_nonneg _)
      _ = ∑ x ∈ J, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2 :=
        sum_fiberwise_of_maps_to code (fun x => ∑ y ∈ H, pairing (Z x) (Z y) ^ 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _
  have split : ∑ x ∈ J, gain (Z x) (t (obs x)) ≤
      ∑ u ∈ J.image obs, Real.sqrt (mass u) := by
    rw [← sum_fiberwise_of_maps_to code (fun x => gain (Z x) (t (obs x)))]
    refine sum_le_sum fun u _ => le_trans ?_ (gram_class (F u) Z (t u))
    exact le_of_eq (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2])
  refine split.trans (Real.le_sqrt_of_sq_le ?_)
  have cs := gram_cs (J.image obs) (fun u => Real.sqrt (mass u))
  have square (u : X) : Real.sqrt (mass u) ^ 2 = mass u := Real.sq_sqrt (pos u)
  simp_rw [square] at cs
  exact cs.trans (mul_le_mul cost total (sum_nonneg fun u _ => pos u)
    ((Nat.cast_nonneg _).trans cost))

end Babai
end
