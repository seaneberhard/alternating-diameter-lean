import WeightedMove

/-! The two roundings for the growing-degree step with a weighted law. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.WeightedSize

private theorem spare {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, 160 * log (n:ℝ) ≤ (n:ℝ)^e := by
  have h := (isLittleO_log_rpow_atTop he).bound (by norm_num : (0:ℝ) < 1/160)
  filter_upwards [eventually_room, tendsto_natCast_atTop_atTop.eventually h] with n hn H
  change ‖log (n:ℝ)‖ ≤ 1/160 * ‖(n:ℝ)^e‖ at H
  rw [Real.norm_of_nonneg hn.plus.le, Real.norm_of_nonneg (rpow_pos_of_pos hn.pos e).le] at H
  linarith only [H]

theorem sizes_pos {a b η : ℝ} {k : ℕ} (gap : a+η < b) (hη : 0 < η)
    (ha : 0 < a) (hb : b ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      let u := ⌊(n:ℝ)^b/(30*log (n:ℝ))⌋₊
      let t := ⌈(n:ℝ)^a⌉₊
      k+2 ≤ n ∧ k < t ∧ t < u ∧ 3*u ≤ n ∧
      (t:ℝ)/u ≤ (n:ℝ)^(-η) ∧
      (n:ℝ)^u * exp (-(⌈(n:ℝ)^b⌉₊:ℝ)/10) ≤ 1/6 := by
  filter_upwards [eventually_room, eventually_ge_atTop (k+2),
    eventually_log ((k:ℝ)+1), spare ha, spare (sub_pos.mpr gap)]
    with n hn kn large coeff budget
  let u := ⌊(n:ℝ)^b/(30*log (n:ℝ))⌋₊
  let t := ⌈(n:ℝ)^a⌉₊
  have np := hn.pos
  have lp := hn.plus
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have lo : (n:ℝ)^a ≤ (t:ℝ) := Nat.le_ceil _
  have hi : (t:ℝ) ≤ 2*(n:ℝ)^a :=
    (Nat.ceil_lt_add_one (rpow_pos_of_pos np a).le).le.trans
      (by linarith only [coeff,L])
  have kt : k < t := by
    exact_mod_cast (show (k:ℝ) < (t:ℝ) by linarith only [lo,coeff,large,lp])
  have le : (n:ℝ)^a ≤ (n:ℝ)^(a+η) :=
    rpow_le_rpow_of_exponent_le hn.one.le (le_add_of_nonneg_right hη.le)
  have room : 4*(n:ℝ)^(a+η) ≤ (n:ℝ)^b/(30*log (n:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_right
      (show 120*log (n:ℝ) ≤ (n:ℝ)^(b-(a+η)) by linarith only [budget,lp])
      (rpow_pos_of_pos np (a+η)).le
    rw [← rpow_add np, sub_add_cancel] at H
    linarith only [H]
  have flo : (n:ℝ)^b/(30*log (n:ℝ)) < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have fit : 2*(n:ℝ)^(a+η) < (u:ℝ) := by
    linarith only [room,flo,le,coeff,L]
  have tu : t < u := by
    exact_mod_cast (show (t:ℝ) < (u:ℝ) by linarith only [hi,le,fit])
  have fhi : (u:ℝ) * (30*log (n:ℝ)) ≤ (n:ℝ)^b :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have third : 3*u ≤ n := by
    have cap : (n:ℝ)^b ≤ (n:ℝ) := (rpow_le_rpow_of_exponent_le hn.one.le hb).trans
      (rpow_one _).le
    have triple := mul_le_mul_of_nonneg_left
      (show 3 ≤ 30*log (n:ℝ) by linarith only [hn.L]) (Nat.cast_nonneg (α:=ℝ) u)
    exact_mod_cast (show 3*(u:ℝ) ≤ (n:ℝ) by linarith only [cap,triple,fhi])
  refine ⟨kn,kt,tu,third,?_,?_⟩
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < u))).mpr
    apply hi.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left fit.le (rpow_pos_of_pos np _).le)
    rw [mul_left_comm, ← rpow_add np, show -η+(a+η) = a by ring]
  · have extra := coeff.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (show a ≤ b by linarith only [gap,hη]))
    have n2 := hn.size
    refine WeightedMove.matching (x:=b) (K:=(⌈(n:ℝ)^b⌉₊:ℝ)) (by omega) le_rfl (Nat.floor_le (by positivity))
      (Nat.le_ceil _) ?_
    exact (show 30 ≤ (n:ℝ)^b by linarith only [extra,L]).trans (Nat.le_ceil _)

/-- Even the crude bound K ≤ n suffices for the movement hypothesis. -/
theorem radius {n : ℕ} {x : ℝ} (hn : Room n) (hx : x ≤ 1) :
    2*((⌈(n:ℝ)^x⌉₊:ℝ)*(n:ℝ)^2) ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) := by
  have cap : (n:ℝ)^x ≤ (n:ℝ) :=
    (rpow_le_rpow_of_exponent_le hn.one.le hx).trans (rpow_one _).le
  have kn : ⌈(n:ℝ)^x⌉₊ ≤ n := Nat.ceil_le.mpr cap
  apply le_trans _ (BallSizes.radii hn).2
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kn) (sq_nonneg (n:ℝ)))
  rw [show (n:ℝ)*(n:ℝ)^2 = (n:ℝ)^3 by ring, ← Real.rpow_ofNat (n:ℝ) 3]
  unfold BallSizes.radius
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

end Diameter250.Faster.Independent.WeightedSize
end
