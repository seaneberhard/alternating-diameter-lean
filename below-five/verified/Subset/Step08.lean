import Subset.Step07

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/ThinPrice.lean -/
noncomputable section
open Real Filter
namespace Diameter250
lemma absorb (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ)^e := by
  filter_upwards [eventually_room, eventually_log (log (max C 1) / e)] with n hn h
  apply (le_max_left C 1).trans
  rw [← log_le_log_iff (zero_lt_one.trans_le (le_max_right _ _))
    (rpow_pos_of_pos hn.pos _),log_rpow hn.pos, mul_comm]
  exact (div_le_iff₀ he).mp h

end Diameter250
end

/-! The variance bound for repeated grids with arbitrary fixed arity. -/

noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinPrice

private lemma decays (C : ℝ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, C / (n : ℝ)^x ≤ δ := by
  filter_upwards [eventually_room, absorb (C/δ) hx] with n hn h
  rw [div_le_iff₀ (rpow_pos_of_pos hn.pos _), mul_comm]
  exact (div_le_iff₀ hδ).mp h

/-- The diagonal contribution decays when the total exponent from the grid
and the bound on the squared entries exceeds one. -/
theorem price (q : ℕ) {A d a t : ℝ} (ha : 0 < a) (hq : 1 < a*(q:ℝ)+d)
    (hA : 1 ≤ A) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : ℕ), (n:ℝ)^a ≤ (l:ℝ) →
      (q:ℝ)*(4*A)^2/(l:ℝ) + 16*(A*(n:ℝ)^(-d))*A*(n:ℝ)/(l:ℝ)^q ≤ t^2/16 := by
  have hδ : 0 < t^2/32 := by positivity
  filter_upwards [eventually_room, decays ((q:ℝ) * (4*A)^2) hδ ha,
    decays (16*A^2) hδ (sub_pos.mpr hq)] with n hn h₁ h₂
  intro l width
  have hp := hn.pos
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have first : (q:ℝ) * (4*A)^2 / l ≤ t^2/32 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) width).trans h₁
  have second : 16*(A*(n:ℝ)^(-d))*A*n / (l:ℝ)^q ≤ t^2/32 := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (rpow_pos_of_pos hp a).le width q)).trans
    calc
      _ = 16*A^2 * ((n:ℝ)^(-d) * n / ((n:ℝ)^a)^q) := by ring
      _ = 16*A^2 / (n:ℝ)^(a * (q:ℝ) + d - 1) := by
        rw [← rpow_add_one hp.ne', ← rpow_mul_natCast hp.le, ← rpow_sub hp,
          div_eq_mul_inv, ← rpow_neg hp.le]
        ring_nf
      _ ≤ _ := h₂
  linarith only [first, second]

end Diameter250.Faster.Independent.ThinPrice
end

/- Sharper/GridVolume.lean -/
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

/- Sharper/MotionVolume.lean -/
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

/- Sharper/ThinMatch.lean -/
noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinMatch
open GridVolume (K)

/-- The number of grid restrictions times the largest permitted atom
eventually leaves at least three quarters of the mass off the diagonal. -/
theorem matching (q : ℕ) {a α : ℝ} (ha : 0 ≤ a) (hab : a < α) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^(K n * q * ⌈(n : ℝ)^a⌉₊) *
      exp (-((n : ℝ)^α)/10) ≤ 1/4 := by
  filter_upwards [eventually_room, eventually_log (660 * (q : ℝ)),
    MotionVolume.log_power 3 hab, absorb 30 (ha.trans_lt hab)] with n hn hq grow large
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have lp := hn.plus
  have one : 1 ≤ (n : ℝ)^a := one_le_rpow hn.one.le ha
  have kp : (K n : ℝ) ≤ 11 * log (n : ℝ) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * log (n : ℝ))).le.trans
      (by linarith only [L])
  have width : (⌈(n : ℝ)^a⌉₊ : ℝ) ≤ 2 * (n : ℝ)^a :=
    (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans (by linarith only [one])
  have count : ((K n * q * ⌈(n : ℝ)^a⌉₊ : ℕ) : ℝ) ≤
      (n : ℝ)^α / (30 * log (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have prod := mul_le_mul (mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg q))
      width (Nat.cast_nonneg _) (by positivity)
    have cost := mul_le_mul_of_nonneg_right hq
      (show 0 ≤ log (n : ℝ)^2 * (n : ℝ)^a by positivity)
    linarith only [mul_le_mul_of_nonneg_right prod lp.le, cost, grow]
  have hn2 : 2 ≤ n := by have := hn.size; omega
  exact (WeightedMove.matching hn2 le_rfl count le_rfl large).trans (by norm_num)

end Diameter250.Faster.Independent.ThinMatch
end

/- Sharper/TensorRatio.lean -/
/-!
For the tensor of a degree-`p+1` eigenvector, the clipping bound on distinct
faces is `2 / (n)ₚ`.  The birthday bound converts this into the counting
bound `4 / n^p` before multiplying the tensor entries by `√(n^p)`.
For the repeated grids, apply `grid_tail` after the union bound over the
`n²` ordered output pairs.
-/

open Filter Real Babai.Alt
namespace Diameter250.Faster.Independent.TensorRatio
open Diameter250.Faster.Independent.Core

/-- The conversion also holds for varying degrees with `p(p-1) ≤ n`. -/
theorem tuple_ratio_of_le {n p : ℕ} (hn : 0 < n)
    (hp : (p : ℝ) * ((p : ℝ) - 1) ≤ (n : ℝ)) :
    2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n : ℝ)^p := by
  rw [tuple_card]
  have half : (1 : ℝ) / 2 ≤ (n.descFactorial p : ℝ) / (n : ℝ)^p := by
    apply le_trans _ (Nat.one_sub_le_descFactorial_div_pow hn p)
    have frac : (p : ℝ) * ((p : ℝ) - 1) / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hp]
    linarith only [frac]
  rw [le_div_iff₀ (by positivity)] at half
  have pos : 0 < (n.descFactorial p : ℝ) := lt_of_lt_of_le (by positivity) half
  rw [div_le_div_iff₀ pos (by positivity)]
  linarith only [half]

theorem tuple_ratio (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n : ℝ)^p := by
  filter_upwards [eventually_ge_atTop (p^2 + 1)] with n hn
  apply tuple_ratio_of_le (by omega)
  have h : (p : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast (by omega : p^2 ≤ n)
  linarith only [h, Nat.cast_nonneg (α := ℝ) p]

/-- Eight log repetitions already suffice for the required failure probability. -/
theorem grid_tail_of_le {n K : ℕ} (hn : 2 ≤ n)
    (hK : 8 * log (n : ℝ) ≤ (K : ℝ)) :
    (n : ℝ)^2 * (1/2 : ℝ)^K ≤ 1/4 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n : ℝ) := by linarith only [hn']
  have power : (n : ℝ)^4 ≤ 2^K := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    have half : (1 : ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    linarith only [hK, mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) K)]
  rw [one_div (2 : ℝ), inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  apply le_trans _ power
  have hsq : (4 : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hn']
  linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (n : ℝ))]

theorem grid_tail :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^2 * (1/2 : ℝ)^⌈10 * log (n : ℝ)⌉₊ ≤ 1/4 := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply grid_tail_of_le hn
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  linarith only [log_nonneg h, Nat.le_ceil (10 * log (n : ℝ))]


end Diameter250.Faster.Independent.TensorRatio

/- Sharper/Thin.lean -/
/-! Weighted grid detection at the exponents in Section 1 of the smaller ball argument. -/

noncomputable section
open Real Filter Finset GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.Thin
variable {cfg : ShortTest.Settings}
open Core

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C m a d : ℝ}

/-- At arity q, a grid with list exponent a can test entries whose squares
are bounded by C n^(-d) whenever aq + d exceeds one. -/
theorem test_at (ha : 0 < a) (ha' : a < cfg.power)
    (hq : 1 < a * (Fintype.card P:ℝ) + d)
    (hc : 1 ≤ C) (hm : 0 < m) (hm1 : m ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
      ShortTest.Inputs cfg b V → lines X C → m ≤ mass X - centre X →
      (∀ z i, X z i ^ 2 ≤ C*(n:ℝ)^(-d)) →
      (cfg.motion*m)^2 / (512*C) ≤ b.ex (err X) + V.ex (err X) := by
  have hρ := cfg.moved
  filter_upwards [eventually_room, GridVolume.nonzero, TensorRatio.grid_tail,
    ThinMatch.matching (Fintype.card P) ha.le ha',
    ThinPrice.price (Fintype.card P) ha hq hc (show 0 < cfg.motion*m/16 by positivity)]
    with n hn nz conf vol price
  intro _ b V X inputs line low hd
  obtain ⟨atoms, motion, mix⟩ := inputs
  let l := ⌈(n:ℝ)^a⌉₊
  let _ : NeZero l := ⟨(Nat.ceil_pos.mpr (rpow_pos_of_pos hn.pos _)).ne'⟩
  let _ : NeZero (GridVolume.K n) := nz.2
  refine ThinExclude.exclude (l:=l) (K:=GridVolume.K n) (μ:=RandomPrefix.asMean V)
    hn cfg.moved cfg.bound atoms motion vol mix line hd hc hm hm1 low
    (price l (Nat.le_ceil _)) conf


/-- The same grid detects both a wide array and a clipped one. -/
theorem test {j : ℕ} (hj : 2 ≤ j) (hj' : 1 < (cfg.power/2)*(j:ℝ))
    (hq : 2 ≤ Fintype.card P) (hc : 1 ≤ C) (hm : 0 < m) (hm1 : m ≤ 1)
    (B : ℝ) (hb : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
      ShortTest.Inputs cfg b V → lines X C → m ≤ mass X - centre X →
      ((∀ z i, X z i ^ 2 ≤ B*(n:ℝ)^(1/(j:ℝ)-1)) ∨ j ≤ Fintype.card P) →
      b.ex (err X) + V.ex (err X) ≤ ε → False := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  have ha := half_pos cfg.pos
  have ha' := half_lt_self cfg.pos
  have hρ := cfg.moved
  have hCB : 1 ≤ C+B := by linarith only [hc,hb]
  have pos : 0 < (cfg.motion*m)^2 / (512*(C+B)) := by positivity
  obtain ⟨d, grow, entry⟩ : ∃ d : ℝ,
      1 < (cfg.power/2)*(Fintype.card P:ℝ) + d ∧
      ∀ {n : ℕ} {X : Arr P n}, lines X C →
        ((∀ z i, X z i ^ 2 ≤ B*(n:ℝ)^(1/(j:ℝ)-1)) ∨ j ≤ Fintype.card P) →
        ∀ z i, X z i ^ 2 ≤ (C+B)*(n:ℝ)^(-d) := by
    by_cases wide : j ≤ Fintype.card P
    · refine ⟨0, ?_, ?_⟩
      · linarith only [hj', mul_le_mul_of_nonneg_left
          (Nat.cast_le (α:=ℝ) |>.mpr wide) ha.le]
      intro n X line _ z i
      rw [neg_zero, rpow_zero, mul_one]
      exact (single_le_sum (f := fun j => X z j ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans
          ((line.1 z).trans (le_add_of_nonneg_right hb.le))
    · refine ⟨-(1/(j:ℝ)-1), ?_, ?_⟩
      · have jp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
        have e := (div_lt_iff₀ jp).mpr hj'
        linarith only [e, ha, mul_le_mul_of_nonneg_left
          (show (2:ℝ) ≤ Fintype.card P by exact_mod_cast hq) ha.le]
      intro n X _ size z i
      rw [neg_neg]
      exact ((size.resolve_right wide) z i).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))
  refine ⟨_, half_pos pos, ?_⟩
  have hρ := cfg.moved
  filter_upwards [test_at (cfg:=cfg) ha ha' grow hCB hm hm1] with n bound
  intro _ b V X inputs line low size small
  have line' : lines X (C+B) :=
    ⟨fun z => (line.1 z).trans (le_add_of_nonneg_right hb.le),
     fun z c i => (line.2 z c i).trans (le_add_of_nonneg_right hb.le)⟩
  exact (not_le_of_gt (half_lt_self pos))
    ((bound inputs line' low (entry line size)).trans small)

end Diameter250.Faster.Independent.Thin
end
