import Six.RouteLayer
import Six.NestSigned

/-!
Paper.tex 2380–2391, 2455–2458, 2664–2673 and 3236–3238.
Bounds for three groups of 400 signed walks. The ceiling in the number
of signs is retained, and the right-turn factor stays explicit in all
three length estimates.
-/
namespace Six.RoutePrices

open Real Diameter250 NestSigned CostBounds
variable {n i h : ℕ} {s X R : ℝ}

/-- An even length preserves alternation between successive signed walks. -/
noncomputable def blocks (n : ℕ) := 2*⌈10 * log (n:ℝ)⌉₊ - 1

theorem count (hn : Room n) : blocks n + 1 = 2*⌈10 * log (n:ℝ)⌉₊ := by
  have := hn.plus
  exact Nat.sub_add_cancel (by have h := Nat.ceil_pos.mpr (show 0 < 10 * log (n:ℝ) by positivity); omega)

theorem factors (hn : Room n) (i : ℕ) :
    (↑(2*(RoutePrices.blocks n+1)*2^i : ℕ):ℝ) ≤ 42 * log (n:ℝ) * 2^i := by
  have hp := hn.plus
  rw [count hn]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hn.long, Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * log (n:ℝ))]

private lemma logs (hn : Room n) {j : ℕ} (hj : 2 ≤ j) :
    10^20 * log (n:ℝ) ≤ log (n:ℝ)^j := by
  have h2 := mul_le_mul_of_nonneg_right (show 10^20 ≤ log (n:ℝ) by
    linarith only [hn.long]) hn.plus.le
  rw [← sq] at h2
  exact h2.trans (pow_le_pow_right₀ (by linarith only [hn.long]) hj)

/-- A union bound on the signed steps suffices for the discard budget.
The narrower 0.809 estimate concerns fixed letters of the square. -/
theorem missing (hn : Room n) (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ)) (hi : i ≤ h)
    {f : ℕ} (hf : (f:ℝ) ≤ (n:ℝ)^(0.809:ℝ)) :
    (↑(2*(RoutePrices.blocks n+1)*2^i : ℕ):ℝ) * f ≤ 0.0000001*(n:ℝ) := by
  have hp := hn.plus
  have ht' := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans ht
  have he := hn.power (x := 0.0748 + 0.809) (y := 1) (by norm_num)
  rw [rpow_add hn.pos, rpow_one] at he
  have h := (mul_le_mul_of_nonneg_right (logs hn (j := 10) (by decide))
    (by positivity : 0 ≤ (n:ℝ)^(0.0748:ℝ) * (n:ℝ)^(0.809:ℝ))).trans he
  apply le_trans (mul_le_mul ((factors hn i).trans
    (mul_le_mul_of_nonneg_left ht' (by positivity))) hf (Nat.cast_nonneg _) (by positivity))
  linarith only [h, hn.pos]

/-- The late displacement price includes the fixed cost of conjugating
the two generators. -/
theorem late (hn : Room n) (hs : 1 ≤ s) (r : ℝ) (hr : r ≤ 0.808) (i : ℕ) :
    3 * (400 * ((↑(2*(RoutePrices.blocks n+1)*2^i : ℕ):ℝ) *
      (s*(n:ℝ)^(0.002+fee r+0.00001)+10^8*s))) ≤ RouteLayer.price n s r i := by
  let a := 0.002 + fee r + 0.00001
  have hp := hn.plus
  have hs0 := zero_le_one.trans hs
  have ha : 0 ≤ a := by
    unfold a fee
    split <;> linarith only [hr]
  have hn1 := Real.one_le_rpow hn.one.le ha
  have sum : s * (n:ℝ)^a + 10^8*s ≤ (1+10^8) * s * (n:ℝ)^a := by
    linarith only [mul_le_mul_of_nonneg_left hn1 hs0]
  have he := hn.power (x := a) (y := 0.002 + fee r + 0.000015) (by unfold a; linarith)
  have h := (mul_le_mul_of_nonneg_right (logs hn (j := 10) (by decide))
    (rpow_pos_of_pos hn.pos a).le).trans he
  have hh := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ s * 2^i)
  have hpay := mul_le_mul (factors hn i) sum (by positivity) (by positivity)
  unfold RouteLayer.price
  unfold a at hh hpay
  linarith only [hh, hpay,
    show 0 ≤ s * (n:ℝ)^(0.002 + fee r + 0.000015) * 2^i by positivity]

/-- Price of the ordinary-length walks at the early exact routing step. -/
theorem early (hn : Room n) (hs : 1 ≤ X) (i : ℕ) :
    3 * (400 * ((↑(2*(RoutePrices.blocks n+1)*2^i : ℕ):ℝ) * (100*X))) ≤
      X*log (n:ℝ)^3 * 2^i / 100 := by
  have hx := zero_le_one.trans hs
  have hp := hn.plus
  have h1 := mul_le_mul_of_nonneg_right (factors hn i) hx
  have h2 := mul_le_mul_of_nonneg_right (logs hn (j := 3) (by decide))
    (by positivity : 0 ≤ X * 2^i)
  linarith only [h1, h2, show 0 ≤ X * log (n:ℝ)^3 * 2^i by positivity]

/-- The quadratic ordinary-length price for displacement routing. -/
theorem ordinary (hn : Room n) (hs : 1 ≤ X) (hr : 0 < R) (i : ℕ) :
    3 * (400 * ((↑(2*(RoutePrices.blocks n+1)*2^i : ℕ):ℝ) * (10000*R*X^2))) ≤
      R*(X*log (n:ℝ)^3)^2 * 2^i / 2 := by
  have hx := zero_le_one.trans hs
  have hp := hn.plus
  have h1 := mul_le_mul_of_nonneg_right (factors hn i)
    (mul_nonneg (mul_nonneg hr.le hx) hx)
  have h2 := mul_le_mul_of_nonneg_right (logs hn (j := 6) (by decide))
    (by positivity : 0 ≤ R * X^2 * 2^i)
  linarith only [h1, h2, show 0 ≤ R * (X*log (n:ℝ)^3)^2 * 2^i by positivity]

end Six.RoutePrices
