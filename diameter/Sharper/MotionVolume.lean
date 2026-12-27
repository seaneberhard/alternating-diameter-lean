import GridVolume

/-!
For the repeated grid in the opening argument take q = Fintype.card P.
The list exponent a can be arbitrarily close to the log-volume exponent b.
In Proposition 5.1, `volume_of_ratio` converts a count of restrictions
into the volume hypothesis for `matching_at`.
-/

noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.MotionVolume
open Diameter250.Faster.Independent.Core
open GridVolume (K)

theorem log_power (k : ℕ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, log (n : ℝ)^k * (n : ℝ)^a ≤ (n : ℝ)^b := by
  have small := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr hab)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_room, tendsto_natCast_atTop_atTop.eventually small] with n hn h
  change ‖log (n : ℝ) ^ (k : ℝ)‖ ≤ 1 * ‖(n : ℝ)^(b-a)‖ at h
  rw [one_mul, rpow_natCast, Real.norm_of_nonneg (pow_nonneg hn.plus.le k),
    Real.norm_of_nonneg (rpow_pos_of_pos hn.pos _).le] at h
  apply (mul_le_mul_of_nonneg_right h (rpow_pos_of_pos hn.pos a).le).trans
  rw [← rpow_add hn.pos, sub_add_cancel]

theorem matching_small (q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ}, (n : ℝ)^b ≤ volume S R →
      (n : ℝ)^(K n * q * ⌈(n : ℝ)^a⌉₊) / (ball S R).card ≤ (n : ℝ)^(-(20 : ℝ)) := by
  filter_upwards [eventually_room, eventually_log (22 * (q : ℝ) + 20), log_power 3 hab]
    with n hn hq grow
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
  apply (BallSizes.fibre_budget hn).mpr
  apply (mul_le_mul_of_nonneg_right count lp.le).trans
  exact (le_of_eq (by ring)).trans (grow.trans vol)

theorem matching_at (q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ}, (n : ℝ)^b ≤ volume S R →
      (n : ℝ)^(K n * q * ⌈(n : ℝ)^a⌉₊) / (ball S R).card ≤ 1/4 := by
  filter_upwards [eventually_room, matching_small q ha hab] with n hn small
  intro S R vol
  apply (small vol).trans
  rw [rpow_neg hn.pos.le, one_div]
  apply inv_anti₀ (by norm_num)
  have four : 4 ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by have := hn.size; omega)
  exact four.trans (by rw [rpow_ofNat]; exact le_self_pow₀ hn.one.le (by decide))

theorem volume_of_ratio {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ} {u : ℕ},
      (n : ℝ)^α ≤ u → (n : ℝ)^u ≤ (ball S R).card → (n : ℝ)^α ≤ volume S R := by
  filter_upwards [eventually_room] with n hn
  intro S R u hu count
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have one : 1 ≤ (n : ℝ)^α := one_le_rpow hn.one.le hα.le
  have budget := log_le_log (pow_pos hn.pos u) count
  rw [log_pow] at budget
  exact hu.trans ((le_mul_of_one_le_right (zero_le_one.trans (one.trans hu)) L).trans budget)


end Diameter250.Faster.Independent.MotionVolume
end
