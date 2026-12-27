import Five

/-! Nearest-endpoint prediction in the coding lemma of smaller-balls. -/

noncomputable section
open Finset
namespace Diameter250.Faster.Independent.CodePrediction

variable {G Ω J : Type*} [Group G] [MulAction G Ω] [Fintype J]

private def sqDist (F : J → Ω → ℝ) (x y : Ω) : ℝ :=
  ∑ j, (F j x - F j y)^2

private theorem sqDist_nonneg (F : J → Ω → ℝ) (x y : Ω) :
    0 ≤ sqDist F x y := sum_nonneg fun _ _ => sq_nonneg _

private theorem sqDist_via (F : J → Ω → ℝ) (x y t : Ω) :
    sqDist F x y ≤ 2 * sqDist F t x + 2 * sqDist F t y := by
  unfold sqDist
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  nlinarith only [sq_nonneg (F j x + F j y - 2 * F j t)]

/-- Predict the second endpoint only if it is strictly nearer. -/
def guess (F : J → Ω → ℝ) (g : G) (z : Ω × Ω) : Bool :=
  if sqDist F (g • z.1) z.2 < sqDist F (g • z.1) z.1 then true else false

private theorem first_bit (F : J → Ω → ℝ) (T : G) (z : Ω × Ω) :
    sqDist F z.1 z.2 * (if guess F T z then 1 else 0 : ℝ) ≤
      4 * sqDist F (T • z.1) z.1 := by
  by_cases h : sqDist F (T • z.1) z.2 < sqDist F (T • z.1) z.1
  · simp [guess, h]
    linarith only [h, sqDist_via F z.1 z.2 (T • z.1)]
  · simpa [guess, h] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (sqDist_nonneg F (T • z.1) z.1)

private theorem second_bit (F : J → Ω → ℝ) (h : Ω → Ω → G)
    (hh : ∀ z w, h z w • z = w) (T : G) (z : Ω × Ω) :
    sqDist F z.1 z.2 * (if guess F (T * h z.1 z.2) z then 0 else 1 : ℝ) ≤
      4 * sqDist F (T • z.2) z.2 := by
  by_cases he : sqDist F (T • z.2) z.2 < sqDist F (T • z.2) z.1
  · simpa [guess, mul_smul, hh, he] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (sqDist_nonneg F (T • z.2) z.2)
  · simp [guess, mul_smul, hh, he]
    linarith only [le_of_not_gt he, sqDist_via F z.1 z.2 (T • z.2)]

variable [Fintype Ω] [Nonempty Ω]

/-- Averaging over the current random pair and fair bit for a fixed later product.
The counting normalization of the coordinates leaves one factor of |Ω| in the
denominator of the pair masses. -/
theorem err_le (F : J → Ω → ℝ) (p : Law (Ω × Ω))
    (hp : ∀ f, p.ex f = ∑ z, ((∑ j, (F j z.1 - F j z.2)^2) /
      (2 * (Fintype.card Ω : ℝ))) * f z)
    (h : Ω → Ω → G) (hh : ∀ z w, h z w • z = w) (T : G) :
    p.ex (fun z => (((if guess F T z then 1 else 0 : ℝ) +
      (if guess F (T * h z.1 z.2) z then 0 else 1 : ℝ)) / 2)) ≤
      2 * (∑ j, ∑ x, (F j (T • x) - F j x)^2) := by
  let D (x : Ω) := sqDist F (T • x) x
  have hn : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hp]
  apply le_trans (b := ∑ z : Ω × Ω, (D z.1 + D z.2) / (Fintype.card Ω : ℝ))
  · refine sum_le_sum fun z _ => ?_
    let a := (if guess F T z then 1 else 0 : ℝ)
    let b := (if guess F (T * h z.1 z.2) z then 0 else 1 : ℝ)
    let d := sqDist F z.1 z.2
    have ha : d * a ≤ 4 * D z.1 := first_bit F T z
    have hb : d * b ≤ 4 * D z.2 := second_bit F h hh T z
    change d / (2 * (Fintype.card Ω : ℝ)) * ((a + b) / 2) ≤ _
    calc
      _ = ((d * a + d * b) / 4) / (Fintype.card Ω : ℝ) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [ha, hb]) hn.le
  · have hs : (∑ z : Ω × Ω, (D z.1 + D z.2)) =
        (Fintype.card Ω : ℝ) * (∑ x, D x) + (Fintype.card Ω : ℝ) * (∑ x, D x) := by
      rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    have hd : (∑ x, D x) = ∑ j, ∑ x, (F j (T • x) - F j x)^2 := by
      unfold D sqDist
      rw [sum_comm]
    rw [← sum_div, hs, ← mul_add, mul_div_cancel_left₀ _ hn.ne', ← two_mul, hd]

end Diameter250.Faster.Independent.CodePrediction
end
