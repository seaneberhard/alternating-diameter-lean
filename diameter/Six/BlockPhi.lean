import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite increments of the radius potential, paper.tex 1749–1761 and 3264–3267. -/

namespace Six.BlockPhi

/-- The potential follows the logarithm up to the cutoff, then its tangent. -/
noncomputable def phi (c x : ℝ) : ℝ :=
  Real.log (min x c) + max (x / c - 1) 0

variable {c x y : ℝ}

theorem phi_eq_log (hc : 0 < c) (hxc : x ≤ c) : phi c x = Real.log x := by
  have h : x / c ≤ 1 := (div_le_iff₀ hc).2 (by rwa [one_mul])
  rw [phi, min_eq_left hxc, max_eq_right (sub_nonpos.mpr h), add_zero]

theorem phi_eq_linear (hc : 0 < c) (hcx : c ≤ x) :
    phi c x = Real.log c + (x / c - 1) := by
  have h : 1 ≤ x / c := (le_div_iff₀ hc).2 (by rwa [one_mul])
  rw [phi, min_eq_right hcx, max_eq_left (sub_nonneg.mpr h)]

private theorem log_bounds (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ Real.log y - Real.log x ∧
    Real.log y - Real.log x ≤ (y - x) / x := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    rw [sub_div, div_self hy.ne']
    linarith only [h]
  · rw [← Real.log_div hy.ne' hx.ne', sub_div, div_self hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy hx)

/-- The two endpoint rectangles bound every increment, even across the cutoff. -/
theorem phi_bounds (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / min y c ≤ phi c y - phi c x ∧
    phi c y - phi c x ≤ (y - x) / min x c := by
  rcases le_total y c with hyc | hcy
  · have hxc := hxy.trans hyc
    rw [min_eq_left hyc, min_eq_left hxc, phi_eq_log hc hyc, phi_eq_log hc hxc]
    exact log_bounds hx (hx.trans_le hxy)
  rw [min_eq_right hcy, phi_eq_linear hc hcy]
  rcases le_total c x with hcx | hxc
  · rw [min_eq_right hcx, phi_eq_linear hc hcx, sub_div]
    constructor <;> linarith
  rw [min_eq_left hxc, phi_eq_log hc hxc]
  obtain ⟨hl, hu⟩ := log_bounds hx hc
  have hr := div_le_div_of_nonneg_left (sub_nonneg.mpr hcy) hx hxc
  rw [sub_div, div_self hc.ne'] at hl
  rw [sub_div, div_self hx.ne'] at hu
  simp only [sub_div, div_self hc.ne'] at hr
  constructor
  · rw [sub_div]
    linarith only [hl]
  · rw [sub_div, div_self hx.ne']
    linarith only [hu, hr]

theorem phi_lower (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / min y c ≤ phi c y - phi c x :=
  (phi_bounds hc hx hxy).1

theorem phi_upper (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    phi c y - phi c x ≤ (y - x) / min x c :=
  (phi_bounds hc hx hxy).2

theorem phi_mono (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    phi c x ≤ phi c y :=
  sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr hxy)
    (le_min (hx.le.trans hxy) hc.le)).trans (phi_lower hc hx hxy))

/-- The left rectangle loses at most a factor of 1 + δ / a for a step of size
at most δ starting above a. This gives an explicit mesh error in line 1761. -/
theorem phi_rect {a δ : ℝ} (hc : 0 < c) (ha : 0 < a) (hax : a ≤ x)
    (hxy : x ≤ y) (hδ : y - x ≤ δ) :
    (y - x) / min x c ≤ (1 + δ / a) * (phi c y - phi c x) := by
  have hx := ha.trans_le hax
  have hd := div_nonneg ((sub_nonneg.mpr hxy).trans hδ) ha.le
  have hm : min y c ≤ (1 + δ / a) * min x c := by
    rcases le_total x c with hxc | hcx
    · rw [min_eq_left hxc, add_mul, one_mul]
      have h := mul_le_mul_of_nonneg_left hax hd
      rw [div_mul_cancel₀ _ ha.ne'] at h
      exact (min_le_left y c).trans (by linarith only [h, hδ])
    · rw [min_eq_right hcx, add_mul, one_mul]
      exact (min_le_right y c).trans (le_add_of_nonneg_right (mul_nonneg hd hc.le))
  apply (div_le_iff₀ (lt_min hx hc)).2
  calc
    y - x ≤ (phi c y - phi c x) * min y c :=
      (div_le_iff₀ (lt_min (hx.trans_le hxy) hc)).1 (phi_lower hc hx hxy)
    _ ≤ (phi c y - phi c x) * ((1 + δ / a) * min x c) :=
      mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (phi_mono hc hx hxy))
    _ = _ := by ring

/-- On the positive range bounded below by a, a forward error of δ can
raise the potential by at most δ / a. A backward error costs nothing. -/
theorem phi_error {a δ : ℝ} (ha : 0 < a) (hac : a ≤ c) (hax : a ≤ x)
    (hay : a ≤ y) (hδ : 0 ≤ δ) (hstep : y - x ≤ δ) : phi c y - phi c x ≤ δ / a := by
  rcases le_total x y with hxy | hyx
  · calc
      phi c y - phi c x ≤ (y - x) / min x c :=
        phi_upper (ha.trans_le hac) (ha.trans_le hax) hxy
      _ ≤ (y - x) / a :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) ha (le_min hax hac)
      _ ≤ δ / a := div_le_div_of_nonneg_right hstep ha.le
  · exact (sub_nonpos.mpr (phi_mono (ha.trans_le hac) (ha.trans_le hay) hyx)).trans
      (div_nonneg hδ ha.le)

/-- The finite endpoint allowance in lines 1761, 2775–2779 and 3264–3267.
The calculation permits an initial undershoot as well as a final overshoot. -/
theorem phi_overshoot {c l h x y a δ : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (hal : a ≤ l) (hax : a ≤ x) (hlh : l ≤ h) (hxy : x ≤ y) (hδ : 0 ≤ δ)
    (hleft : l - x ≤ δ) (hright : y - h ≤ δ) :
    phi c y - phi c x ≤ (phi c h - phi c l) + 2 * (δ / a) := by
  linarith only [phi_error ha hac hax hal hδ hleft,
    phi_error ha hac (hal.trans hlh) (hax.trans hxy) hδ hright]

end Six.BlockPhi
