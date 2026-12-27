import EntryMix
import Improved.Scale

/-!
Section 3 of smaller-balls.tex. Both comparisons are with the same walk M.
Here c and d are the gaps of W₀ and W₁, and a can be taken to be ck c.
-/
noncomputable section
namespace Diameter250.Faster.Independent.PowerBudget

def T₀ (H : ℕ) (L : ℝ) : ℕ := ⌈12000 * (H : ℝ) * L⌉₊
def T₁ (H k : ℕ) (L a : ℝ) : ℕ := ⌈12 * (k : ℝ) * H * L^2 / a⌉₊
def ck (c : ℝ) : ℝ := 4 * c / 12009
def cp (k : ℕ) (a d : ℝ) : ℝ := a * d / (21 * (k : ℝ))

variable {K H k : ℕ} {a c d L D E : ℝ}

theorem ck_pos (hc : 0 < c) : 0 < ck c := by
  unfold ck
  positivity

theorem ck_le_one (hc : c ≤ 1) : ck c ≤ 1 := by
  unfold ck
  linarith only [hc]

theorem cp_pos (hk : 1 ≤ k) (ha : 0 < a) (hd : 0 < d) : 0 < cp k a d := by
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  unfold cp
  positivity

theorem cp_le_one (hk : 1 ≤ k) (ha : 0 < a) (ha' : a ≤ 1) (hd : d ≤ 1) :
    cp k a d ≤ 1 := by
  have k1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  unfold cp
  apply (div_le_iff₀ (show 0 < 21 * (k : ℝ) by linarith only [k1])).mpr
  linarith only [mul_le_mul_of_nonneg_left hd ha.le, ha', k1]

theorem pair_le_one (hH : 1 ≤ H) : 1 / (512 * (H : ℝ)) ≤ 1 := by
  have H1 : 1 ≤ (H : ℝ) := Nat.one_le_cast.mpr hH
  apply (div_le_iff₀ (show 0 < 512 * (H : ℝ) by linarith only [H1])).mpr
  linarith only [H1]

theorem fixed_le_one (hH : 1 ≤ H) (hL : 1 ≤ L) (ha : a ≤ 1) :
    a / ((H : ℝ) * L) ≤ 1 := by
  have hl := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hH : 1 ≤ (H : ℝ)) hL
  rw [div_le_iff₀ (zero_lt_one.trans_le hl), one_mul]
  exact ha.trans hl

/-- The first power covers the 22 log n payment for ordered pairs. -/
theorem pair_mix (hH : 1 ≤ H) (hL : 1 ≤ L) :
    11 * (2 : ℝ) * L ≤ (T₀ H L : ℝ) * (1 / (512 * (H : ℝ))) := by
  have Hp : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hl : 0 < L := zero_lt_one.trans_le hL
  have h : 12000 * (H : ℝ) * L ≤ (T₀ H L : ℝ) := Nat.le_ceil _
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [h, mul_pos Hp hl]

/-- The second power covers the 11 k log n payment at degree k. -/
theorem fixed_mix (hH : 1 ≤ H) (hL : 1 ≤ L) (k : ℕ) (ha : 0 < a) (_ha' : a ≤ 1) :
    11 * (k : ℝ) * L ≤ (T₁ H k L a : ℝ) * (a / ((H : ℝ) * L)) := by
  have Hp : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have hl : 0 < L := zero_lt_one.trans_le hL
  have h : 12 * (k : ℝ) * H * L^2 / a ≤ (T₁ H k L a : ℝ) := Nat.le_ceil _
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ ha).mp h, show 0 ≤ (k : ℝ) * H * L^2 by positivity]

/-- The first ceiling costs at most one extra copy of HL. -/
theorem fixed_cost (hK : 1 ≤ K) (hKH : K ≤ H) (hL : 1 ≤ L) :
    8 * (K : ℝ) + T₀ H L ≤ 12009 * ((H : ℝ) * L) := by
  have H1 : 1 ≤ (H : ℝ) := Nat.one_le_cast.mpr (hK.trans hKH)
  have hl : 0 < L := zero_lt_one.trans_le hL
  have t : (T₀ H L : ℝ) < 12000 * (H : ℝ) * L + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [t, H1, (Nat.cast_le.mpr hKH : (K : ℝ) ≤ H),
    le_mul_of_one_le_right (Nat.cast_nonneg H : (0 : ℝ) ≤ H) hL]

theorem fixed_gap (hK : 1 ≤ K) (hKH : K ≤ H) (hL : 1 ≤ L) (_hc : 0 < c)
    (hD : 0 ≤ D) (cmp : c * E ≤ (8 * (K : ℝ) + T₀ H L) * D / 4) :
    ck c / ((H : ℝ) * L) * E ≤ D := by
  have Hp : 0 < (H : ℝ) := Nat.cast_pos.mpr (hK.trans hKH)
  have hl : 0 < L := zero_lt_one.trans_le hL
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ck]
  linarith only [cmp, mul_le_mul_of_nonneg_right (fixed_cost hK hKH hL) hD]

/-- The second comparison pays a single H. Keep a on the left to avoid
taking a reciprocal bound on the ceiling. -/
theorem growing_cost (hK : 1 ≤ K) (hKH : K ≤ H) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (ha : 0 < a) (ha' : a ≤ 1) :
    (8 * (K : ℝ) + T₁ H k L a) * a ≤ 21 * (k : ℝ) * (H * L^2) := by
  have H1 : 1 ≤ (H : ℝ) := Nat.one_le_cast.mpr (hK.trans hKH)
  have k1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hK' : (K : ℝ) ≤ H := Nat.cast_le.mpr hKH
  have hs : (H : ℝ) ≤ (k : ℝ) * (H * L^2) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg H) (one_le_pow₀ hL (n := 2))).trans
      (le_mul_of_one_le_left (by positivity) k1)
  have t : (T₁ H k L a : ℝ) < 12 * (k : ℝ) * H * L^2 / a + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have t' := mul_lt_mul_of_pos_right t ha
  rw [add_mul, div_mul_cancel₀ _ ha.ne'] at t'
  linarith only [t', H1, hK', hs, ha',
    mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]

theorem growing_gap (hK : 1 ≤ K) (hKH : K ≤ H) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (ha : 0 < a) (ha' : a ≤ 1) (_hd : 0 < d)
    (hD : 0 ≤ D) (cmp : d * E ≤ (8 * (K : ℝ) + T₁ H k L a) * D) :
    cp k a d / ((H : ℝ) * L^2) * E ≤ D := by
  have Hp : 0 < (H : ℝ) := Nat.cast_pos.mpr (hK.trans hKH)
  have kp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hl : 0 < L := zero_lt_one.trans_le hL
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), cp,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left cmp ha.le,
    mul_le_mul_of_nonneg_right (growing_cost hK hKH hL hk ha ha') hD]

open Real

variable {n t : ℕ} {x : ℝ}

/-- The final ceiling pays for the collision test with gap c/(HL²). -/
theorem price (hn : Room n) (hH : 1 ≤ H) (t : ℕ) (hc : 0 < c) :
    (t : ℝ) * log (n : ℝ) ≤ (⌈(H : ℝ) * t * log (n : ℝ)^3 / c⌉₊ : ℝ) *
      (c / ((H : ℝ) * log (n : ℝ)^2)) := by
  have Hp : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
  have lp := hn.plus
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h := (div_le_iff₀ hc).mp (Nat.le_ceil ((H : ℝ) * t * log (n : ℝ)^3 / c))
  linarith only [h]

private lemma ceil_power {j : ℕ} {y : ℝ} (hn : Room n) (hy : 0 ≤ y)
    (hj : j = ⌈(n : ℝ)^y⌉₊) : (j : ℝ) ≤ 2 * (n : ℝ)^y := by
  subst j
  have h := one_le_rpow hn.one.le hy
  exact (Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg n) y)).le.trans
    (by linarith only [h])

/-- The two rounded powers cost at most 4 n^(2x + .000007).
The remaining slack absorbs the three logarithms, the constant and the last ceiling. -/
theorem steps (hn : Room n) (lo : 9070/100000 ≤ x)
    (hH : H = ⌈(n : ℝ)^(x + 1/100000)⌉₊)
    (ht : t = ⌈(n : ℝ)^(x - 3/1000000)⌉₊)
    (hc : 0 < c) (big : 8 / c ≤ log (n : ℝ)) :
    (⌈(H : ℝ) * t * log (n : ℝ)^3 / c⌉₊ : ℝ) ≤ (n : ℝ)^(2*x + 12/1000000) := by
  let y := x + 1/100000 + (x - 3/1000000)
  let z := (n : ℝ)^y
  have z1 : 1 ≤ z := one_le_rpow hn.one.le (by unfold y; linarith only [lo])
  have zp := zero_lt_one.trans_le z1
  have l1 : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have lp := hn.plus
  have ht' := ceil_power (y := x - 3/1000000) hn (by linarith only [lo]) ht
  have hH' := ceil_power (y := x + 1/100000) hn (by linarith only [lo]) hH
  have both : (H : ℝ) * t ≤ 4 * z := by
    apply (mul_le_mul hH' ht' (by positivity) (by positivity)).trans
    unfold z y
    rw [rpow_add hn.pos (x + 1/100000) (x - 3/1000000)]
    exact le_of_eq (by ring)
  have mult : (H : ℝ) * t * log (n : ℝ)^3 / c ≤ log (n : ℝ)^4 * z / 2 := by
    rw [div_le_iff₀ hc]
    have B := (div_le_iff₀ hc).mp big
    linarith only [mul_le_mul_of_nonneg_right both (pow_nonneg lp.le 3),
      mul_le_mul_of_nonneg_right B (mul_nonneg (pow_nonneg lp.le 3) zp.le)]
  have two : 2 ≤ log (n : ℝ)^4 * z :=
    (show 2 ≤ log (n : ℝ) by linarith only [hn.L]).trans
      ((le_self_pow₀ l1 (by decide : 4 ≠ (0 : ℕ))).trans
        (le_mul_of_one_le_right (pow_nonneg lp.le 4) z1))
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  apply le_trans _ (hn.power (show y + 1/10^12 ≤ 2*x + 12/1000000 by unfold y; linarith))
  have scale := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ l1 (by decide : 4 ≤ (10 : ℕ))) zp.le
  change _ ≤ log (n : ℝ)^10 * z
  linarith only [mult, two, scale]


end Diameter250.Faster.Independent.PowerBudget
end
