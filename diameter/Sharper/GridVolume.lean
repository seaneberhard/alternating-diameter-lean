import OpenCore

/-!
For a repeated grid in the opening argument, take q = Fintype.card P.
The union of all lists contains at most K n * q * l n letters, so
`matching` bounds the coincidence probability in the resampling coupling.
`matching_at` allows the same counting step at smaller exponents if a
shorter list suffices for the other estimates.
-/

noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.GridVolume
open Diameter250.Faster.Independent.Core

abbrev l (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (251/1000 : ℝ)⌉₊
abbrev K (n : ℕ) : ℕ := ⌈10 * log (n : ℝ)⌉₊

theorem matching_at (q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a + 1/10^12 ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ}, (n : ℝ)^b ≤ volume S R →
      (n : ℝ)^(K n * q * ⌈(n : ℝ)^a⌉₊) / (ball S R).card ≤ 1/4 := by
  filter_upwards [eventually_room, eventually_log (22 * (q : ℝ) + 20)] with n hn hq
  intro S R vol
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have lp := hn.plus
  have one : 1 ≤ (n : ℝ)^a := one_le_rpow hn.one.le ha
  have kp : (K n : ℝ) ≤ 11 * log (n : ℝ) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * log (n : ℝ))).le.trans
      (by linarith only [L])
  have width : (⌈(n : ℝ)^a⌉₊ : ℝ) ≤ 2 * (n : ℝ)^a :=
    (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans (by linarith only [one])
  have base : 1 ≤ log (n : ℝ) * (n : ℝ)^a := one_le_mul_of_one_le_of_one_le L one
  have count : ((K n * q * ⌈(n : ℝ)^a⌉₊ : ℕ) : ℝ) + 20 ≤
      log (n : ℝ)^2 * (n : ℝ)^a := by
    push_cast
    have prod := mul_le_mul (mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg q))
      width (Nat.cast_nonneg _) (by positivity)
    have cost := mul_le_mul_of_nonneg_right hq (zero_le_one.trans base)
    linarith only [prod, cost, base]
  apply le_trans _ (show (n : ℝ)^(-(20 : ℝ)) ≤ 1/4 from ?_)
  · apply (BallSizes.fibre_budget hn).mpr
    apply (mul_le_mul_of_nonneg_right count lp.le).trans
    apply le_trans _ ((hn.power hab).trans vol)
    have grow : log (n : ℝ)^3 ≤ log (n : ℝ)^10 :=
      pow_le_pow_right₀ L (by decide)
    linarith only [mul_le_mul_of_nonneg_right grow (zero_le_one.trans one)]
  · rw [rpow_neg hn.pos.le, one_div]
    apply inv_anti₀ (by norm_num)
    have four : 4 ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by have := hn.size; omega)
    exact four.trans (by rw [rpow_ofNat]; exact le_self_pow₀ hn.one.le (by decide))

theorem matching (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ}, (n : ℝ)^(252/1000 : ℝ) ≤ volume S R →
      (n : ℝ)^(K n * q * l n) / (ball S R).card ≤ 1/4 :=
  matching_at q (a := 251/1000) (b := 252/1000) (by norm_num) (by norm_num)

theorem large : ∀ᶠ n : ℕ in atTop, (n : ℝ)^(252/1000 : ℝ) ≤ √(n : ℝ) * log (n : ℝ)^2 := by
  filter_upwards [eventually_room] with n hn
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  apply le_trans _ (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_pow₀ L))
  rw [sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem nonzero : ∀ᶠ n : ℕ in atTop, NeZero (l n) ∧ NeZero (K n) := by
  filter_upwards [eventually_room] with n hn
  exact ⟨⟨(Nat.ceil_pos.mpr (rpow_pos_of_pos hn.pos _)).ne'⟩,
    ⟨(Nat.ceil_pos.mpr (mul_pos (by norm_num) hn.plus)).ne'⟩⟩


end Diameter250.Faster.Independent.GridVolume
end
