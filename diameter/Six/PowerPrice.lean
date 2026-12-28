import Improved.Scale
import Six.CostOpening

/-! The two trace tests of §17 with the new choices in §23. We allow a loss
of 2 × 10⁻¹⁰ in the tuple exponent and explicit padding of the last power. -/
noncomputable section
open Real Diameter250
namespace Six.PowerPrice

def price (x : ℝ) : ℝ := 2.000002 * log (1/x)
def pad (n : ℕ) : ℕ := ⌈(n : ℝ) * log (n:ℝ)⌉₊
variable {n t m q r : ℕ} {x a d : ℝ}

lemma price_loss (hx : 0.014 ≤ x) :
    price (x - 0.0000000002) ≤ price x + 0.000001 := by
  have p : 0 < x := by linarith
  have y : 0 < x - 0.0000000002 := by linarith
  have l := log_le_sub_one_of_pos (div_pos p y)
  have h : x / (x - 0.0000000002) ≤ 1.0000001 := by
    apply (div_le_iff₀ y).mpr
    linarith
  rw [log_div p.ne' y.ne'] at l
  unfold price
  rw [one_div, one_div, log_inv, log_inv]
  linarith

lemma pad_le (hn : Room n) :
    (pad n : ℝ) ≤ (n:ℝ) ^ (1.0001:ℝ) := by
  have h := hn.long
  have h1 : 1 < log (n:ℝ) := by linarith only [h]
  have h2 := pow_le_pow_right₀ h1.le (by decide : 2 ≤ (10:ℕ))
  have h3 : log (n:ℝ) + 1 ≤ log (n:ℝ) ^ 10 := by
    apply le_trans _ h2
    nlinarith only [show 2 ≤ log (n:ℝ) by linarith only [h]]
  have lp := hn.plus
  apply (Nat.ceil_lt_add_one (mul_nonneg hn.pos.le lp.le)).le.trans
  apply le_trans _ (hn.power (x := 1) (y := 1.0001) (by norm_num))
  rw [rpow_one]
  linarith only [hn.one, mul_le_mul_of_nonneg_right h3 hn.pos.le]

/-- Cost of climbing from tuple level t and taking r further factors. -/
theorem power (hn : Room n) (hx : 0.014 ≤ x) (hx' : x ≤ 0.24)
    (ha : 0 ≤ a) (hm : (m:ℝ) ≤ (n:ℝ)^(a + 0.0001))
    (hl : (x - 0.0000000002) * log (n:ℝ) ≤ log (t:ℝ))
    (hr : 6 * (r:ℝ) * (2 + 10^14) ≤ (n:ℝ) ^ (0.0001:ℝ))
    (steps : log ((q:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) +
      2000002/1000000 * log (n:ℝ) * (log (log n) - log (log t))) :
    6 * (↑((q + pad n)*r) : ℝ) ≤ (n:ℝ) ^ (a + price x + 0.0003) := by
  have hp := hn.pos
  have lp := hn.plus
  have y : 0 < x - 0.0000000002 := by linarith only [hx]
  have D : 2.000002 * (log (log (n:ℝ)) - log (log (t:ℝ))) ≤
      price x + 0.000001 := by
    have z := log_le_log (mul_pos y lp) hl
    rw [log_mul y.ne' lp.ne'] at z
    apply le_trans _ (price_loss hx)
    unfold price
    rw [one_div, log_inv]
    linarith only [z]
  have core : (q:ℝ) ≤ ((m:ℝ)+10^14) * (n:ℝ)^(price x + 0.000001) := by
    apply le_trans (show (q:ℝ) ≤ q + 10^14 by linarith)
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_rpow hp]
    linarith only [steps, mul_le_mul_of_nonneg_left D lp.le]
  have m1 := Real.one_le_rpow hn.one.le (show 0 ≤ a + 0.0001 by linarith)
  have cost : (q:ℝ) ≤ (1+10^14) * (n:ℝ)^(a + price x + 0.0002) := by
    apply core.trans
    have mm : (m:ℝ) + 10^14 ≤ (1+10^14) * (n:ℝ)^(a+0.0001) := by
      linarith only [hm,m1]
    apply (mul_le_mul_of_nonneg_right mm (rpow_pos_of_pos hp (price x + 0.000001)).le).trans
    rw [mul_assoc, ← rpow_add hp]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn.one.le (by linarith)) (by positivity)
  have pad' : (pad n:ℝ) ≤ (n:ℝ)^(a + price x + 0.0002) := by
    apply (pad_le hn).trans
    apply rpow_le_rpow_of_exponent_le hn.one.le
    have h : 1 < price x := CostOpening.trace_power hx hx'
    linarith
  rw [Nat.cast_mul,Nat.cast_add]
  calc
    _ = 6 * (r:ℝ) * (q + (pad n:ℝ)) := by ring
    _ ≤ 6 * r * ((2 + 10^14) * (n:ℝ) ^ (a + price x + 0.0002)) :=
      mul_le_mul_of_nonneg_left (by linarith only [cost,pad']) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply (mul_le_mul_of_nonneg_right hr (rpow_pos_of_pos hp _).le).trans
      rw [← rpow_add hp, show (0.0001:ℝ) + (a + price x + 0.0002) =
        a + price x + 0.0003 by ring]

theorem obstruct (hn : Room n) {M : ℕ}
    (up : 6 * (M:ℝ) ≤ (n:ℝ)^(a + price x + 0.0003))
    (down : (n:ℝ) ^ (8.187:ℝ) ≤ 6 * ((n:ℝ)^(d + 0.0001))^2 * M) :
    6.219 ≤ 1.626 + d + CostOpening.P x + (a-x)/2 := by
  have e : (8.187:ℝ) ≤ 2*(d + 0.0001) + (a + price x + 0.0003) := by
    apply (strictMono_rpow_of_base_gt_one hn.one).le_iff_le.mp
    rw [rpow_add hn.pos, mul_comm (2:ℝ), rpow_mul hn.pos.le, rpow_two]
    apply down.trans
    rw [mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left up (sq_nonneg _)
  rw [CostOpening.P_eq]
  unfold price at e
  linarith only [e]

end Six.PowerPrice
