import ProfileBudget
import ProfileJoin
import Rise

/-!
The two numerical examples in Corollary 5.2.  The premise `step` is the
fixed-degree opening increment, common to both cases.  In Section 6 use
`case26 step` directly as the upper endpoint of `EarlyInduct.early_five`.
The general bound uses the exponents admitted by the fixed grid estimates.
-/
noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ProfileCases

private theorem short {n : ℕ} (hn : Room n) {x : ℝ} (hx : x ≤ 399/100) :
    2 * (n : ℝ)^x ≤ (n : ℝ)^4 / (12800 * log (n : ℝ)^2) := by
  have hl := hn.plus
  have h : 25600 ≤ log (n : ℝ)^8 :=
    (show 25600 ≤ log (n : ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  have scale : 25600 * log (n : ℝ)^2 ≤ log (n : ℝ)^10 := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (log (n : ℝ)))]
  have top := hn.power (by linarith only [hx] : x + 1/10^12 ≤ 4)
  rw [rpow_ofNat] at top
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [top, mul_le_mul_of_nonneg_right scale (rpow_pos_of_pos hn.pos x).le]

private theorem price {n : ℕ} (hn : Room n) {x c : ℝ}
    (slack : 2 ≤ (n : ℝ)^((c-x)/2)) :
    (n : ℝ)^x + (n : ℝ)^((c-x)/2) * (n : ℝ)^x ≤ (n : ℝ)^c := by
  have size := rpow_pos_of_pos hn.pos x
  let e := (c-x)/2
  calc
    (n : ℝ)^x + (n : ℝ)^e * (n : ℝ)^x ≤ 2 * ((n : ℝ)^e * (n : ℝ)^x) := by
      linarith only [size, mul_le_mul_of_nonneg_right slack size.le]
    _ ≤ (n : ℝ)^e * ((n : ℝ)^e * (n : ℝ)^x) :=
      mul_le_mul_of_nonneg_right slack (by positivity)
    _ = (n : ℝ)^c := by
      rw [← mul_assoc, ← rpow_add hn.pos, ← rpow_add hn.pos,
        show e+e+x = c by unfold e; ring]

/-- The profile at a fixed admissible tuple exponent a.  Enlarge the
input radius to at least n³ before applying the opening. -/
theorem profile (step : ∀ p : ℕ, 2 ≤ p → Rise.Step p) {a b c r : ℝ}
    (ha : 1/10 ≤ a) (gap : 3/10000 ≤ b-a) (lo : 252/1000 ≤ b) (hb : b < 1)
    (hr : max 3 r < c) (hc : c ≤ 399/100)
    (pay : 2*c+b+20073/10000*log (1/a) ≤ 89995/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n : ℝ)^b ≤ volume S ((n : ℝ)^r) → diam S ≤ (n : ℝ)^5 := by
  let x := max 3 r
  have he : 0 < (c-x)/2 := half_pos (sub_pos.mpr hr)
  filter_upwards [eventually_room, absorb 2 he, combine_five, finish_five,
    Rise.fixed step 600000 (by decide) he,
    ProfileJoin.start ha gap hb hc pay] with n hn slack small finish law start
  intro S gen vol
  by_cases move : NeedsMixing S
  · have big : (n : ℝ)^b ≤ volume S ((n : ℝ)^x) :=
      vol.trans (volume_le (ball_mono (rpow_le_rpow_of_exponent_le hn.one.le (le_max_right 3 r))))
    have base : (n : ℝ)^3 ≤ (n : ℝ)^x := by
      simpa only [rpow_ofNat] using rpow_le_rpow_of_exponent_le hn.one.le (le_max_left (3:ℝ) r)
    have limit := short hn (hr.le.trans hc)
    have lvl := law gen move base limit ((rpow_le_rpow_of_exponent_le hn.one.le lo).trans big)
    rw [← Real.rpow_natCast]
    exact finish gen (start move (by positivity) (by positivity) limit (price hn slack) big lvl)
  · exact small gen (fun h => (move h).elim)

theorem case26 (step : ∀ p : ℕ, 2 ≤ p → Rise.Step p) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n : ℝ)^(26/100 : ℝ) ≤ volume S ((n : ℝ)^3) → diam S ≤ (n : ℝ)^5 := by
  filter_upwards [profile step (r:=3) (a:=2597/10000) (b:=26/100) (c:=3004/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ProfileBudget.budget26] with n finish
  intro S gen vol
  apply finish gen
  rw [rpow_ofNat]
  exact vol

theorem case47 (step : ∀ p : ℕ, 2 ≤ p → Rise.Step p) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n : ℝ)^(47/100 : ℝ) ≤ volume S ((n : ℝ)^(7/2 : ℝ)) → diam S ≤ (n : ℝ)^5 :=
  profile step (r:=7/2) (a:=4697/10000) (b:=47/100) (c:=3504/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ProfileBudget.budget47

end Diameter250.Faster.Independent.ProfileCases
end
