import LargeBall

/-! In the fixed-degree opening, use `pair_radius` at exponent e/2 to
absorb the pair law into the base radius R, then `power_radius` at e
to pay for the logarithmic amplification, including its ceiling.
Only R ≥ n^3 is needed for the combined estimate. -/

noncomputable section
open Real Filter
namespace Diameter250.Faster.Independent.RatePower

variable {e δ : ℝ}

private lemma log_bound (c : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, c * log (n : ℝ) ≤ (n : ℝ)^e := by
  have h := ((isLittleO_log_rpow_atTop he).const_mul_left c).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  have b : |c * log (n : ℝ)| ≤ (n : ℝ)^e := by
    simpa only [norm_eq_abs, one_mul,
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) e)] using hn
  exact (le_abs_self _).trans b

/-- Cost of promoting the contraction at degree k+1 to an entrywise law.
This also works for k = 0 and for any nonnegative base radius. -/
theorem power_radius (k : ℕ) (hδ : 0 < δ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ {R r : ℝ}, 0 ≤ R → r ≤ (n : ℝ)^(e/2) * R →
      (⌈11 * (↑(k+1) : ℝ) * log (n : ℝ) / δ⌉₊ : ℝ) * (R + r) ≤ (n : ℝ)^e * R := by
  have half : 0 < e/2 := half_pos he
  filter_upwards [eventually_room, log_bound (2 * (11 * (↑(k+1) : ℝ) / δ + 1)) half]
    with n hn cost
  intro R r hR hr
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have l := hn.plus
  have x : 1 ≤ (n : ℝ)^(e/2) := one_le_rpow hn.one.le half.le
  let m := (⌈11 * (↑(k+1) : ℝ) * log (n : ℝ) / δ⌉₊ : ℝ)
  have sm : 2 * m ≤ (n : ℝ)^(e/2) := by
    have cm : m < 11 * (↑(k+1) : ℝ) / δ * log (n : ℝ) + 1 := by
      rw [div_mul_eq_mul_div]
      exact Nat.ceil_lt_add_one (by positivity)
    linarith only [cost, cm, L]
  have scale : R + r ≤ 2 * ((n : ℝ)^(e/2) * R) := by
    linarith only [hr, le_mul_of_one_le_left hR x]
  calc
    m * (R + r) ≤ m * (2 * ((n : ℝ)^(e/2) * R)) :=
      mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg _)
    _ = 2 * m * ((n : ℝ)^(e/2) * R) := by ring
    _ ≤ (n : ℝ)^(e/2) * ((n : ℝ)^(e/2) * R) :=
      mul_le_mul_of_nonneg_right sm (mul_nonneg (zero_le_one.trans x) hR)
    _ = (n : ℝ)^e * R := by rw [← mul_assoc, ← rpow_add hn.pos, add_halves]

/-- Pair transport needs only arbitrarily small polynomial slack above n^3. -/
theorem pair_radius (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ {R : ℝ}, (n : ℝ)^3 ≤ R →
      180 * (n : ℝ)^3 * log (n : ℝ)^2 ≤ (n : ℝ)^e * R := by
  filter_upwards [eventually_room, log_bound 180 (half_pos he)] with n hn b
  intro R hR
  have l := hn.plus
  have scale : 180 * log (n : ℝ)^2 ≤ (n : ℝ)^e := by
    have h := mul_self_le_mul_self (by positivity) b
    rw [← rpow_add hn.pos, add_halves] at h
    linarith only [h, sq_nonneg (log (n : ℝ))]
  rw [mul_right_comm]
  exact mul_le_mul scale hR (by positivity) (by positivity)

/-- The two costs together at the same slack e. -/
theorem opening_radius (k : ℕ) (hδ : 0 < δ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ {R : ℝ}, (n : ℝ)^3 ≤ R →
      (⌈11 * (↑(k+1) : ℝ) * log (n : ℝ) / δ⌉₊ : ℝ) *
        (R + 180 * (n : ℝ)^3 * log (n : ℝ)^2) ≤ (n : ℝ)^e * R := by
  filter_upwards [power_radius k hδ he, pair_radius (half_pos he)] with n hp hpair
  intro R hR
  exact hp (le_trans (by positivity) hR) (hpair hR)

end Diameter250.Faster.Independent.RatePower
end
