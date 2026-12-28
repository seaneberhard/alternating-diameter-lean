import Six.CostLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The routes in §23 of the paper (lines 3249–3256), including the two-sided
entropy restriction at lines 2664–2667 and the weights at lines 2444–2457.
The check only tests feasibility. Minimality of the selected depth and
multiplier was used to find good choices, and is not required in the proof.
-/

namespace Six.CostRoute
open Real

noncomputable def zeta (e : ℝ) : ℝ := 0.18 + 2 * (e - 0.30) + 6 * (e - 0.30)^2

noncomputable def aStar (e lam : ℝ) : ℝ := √2 * zeta e / (lam - √2)

noncomputable def bStar (e lam : ℝ) : ℝ := (aStar e lam + 2 * zeta e) / (lam - 1)

noncomputable def weight (e d lam : ℝ) : ℝ :=
  (d * log lam - e * log (zeta e)) / log 2

noncomputable def tree (e d : ℝ) : ℝ :=
  (e * log (d / e) + (d - e) * log (d / (d - e))) / log 2

theorem tree_eq {e d : ℝ} (he : 0 < e) (hd : e < d) :
    tree e d = (d * log d - e * log e - (d - e) * log (d - e)) / log 2 := by
  have h := (he.trans hd).ne'
  rw [tree, log_div h he.ne', log_div h (sub_pos.mpr hd).ne']
  ring

structure Weights (e lam : ℝ) : Prop where
  lam_gt : √2 < lam
  lam_one : 1 < lam
  a_pos : 0 < aStar e lam
  b_pos : 0 < bStar e lam
  a_eq : lam * aStar e lam = √2 * (aStar e lam + zeta e)
  b_eq : lam * bStar e lam = aStar e lam + bStar e lam + 2 * zeta e
  root : 2 * bStar e lam + 2 * zeta e + 0.00001 < lam

structure Valid (e d lam u W : ℝ) : Prop where
  e_low : 0.175 ≤ e
  e_high : e ≤ 0.4
  d_low : 1 < d
  split : 2 * e < d
  z_pos : 0 < zeta e
  z_lt : zeta e < 1
  weights : Weights e lam
  entropy_low : 1.00001 < tree e d
  entropy_high : tree e d * u < 0.2316
  weight_low : (1 + d) / 2 < CostRoute.weight e d lam
  weight : CostRoute.weight e d lam ≤ W
  entropy_margin : tree e d * u + 0.0005 < 0.2316

theorem Valid.weaken_u {e d lam u W v : ℝ} (h : Valid e d lam u W) (hv : v ≤ u) :
    Valid e d lam v W := by
  have ht : 0 ≤ tree e d := le_trans (by norm_num) h.entropy_low.le
  have hmono := mul_le_mul_of_nonneg_left hv ht
  exact { h with
    entropy_high := hmono.trans_lt h.entropy_high
    entropy_margin := (add_le_add_left hmono _).trans_lt h.entropy_margin }

/-- The integer value of ζ measured in millionths. -/
def z (e : ℕ) : ℕ := 6 * e^2 + 120000 - 1600 * e

/-- Clearing positive denominators with 1.414213563 as an upper bound for √2. -/
def rootCheck (Z L : ℕ) : Prop :=
  (2414213563 + (2 * Z + 10) * 1000) * L^2 * 1000 + 4 * Z * L * 1000000000 +
    1414213563 * 10000 <
  L^3 * 1000000000 + 1414213563 * L * 1000000 + (2 * Z + 10) * 2414213563 * L

instance (Z L : ℕ) : Decidable (rootCheck Z L) := by unfold rootCheck; infer_instance

private theorem z_scale (e : ℕ) (hz : 0 < z e) :
    zeta (e / 1000) = (z e : ℝ) / 1000000 := by
  unfold z at hz ⊢
  rw [Nat.cast_sub (by omega : 1600 * e ≤ 6 * e^2 + 120000)]
  push_cast
  unfold zeta
  ring

private theorem root_bound (e lam : ℝ) (hz : 0 < zeta e) (hl : 1.414213563 < lam)
    (hc : (2.414213563 + 2 * zeta e + 0.00001) * lam^2 + 4 * zeta e * lam +
      0.00001 * 1.414213563 <
      lam^3 + 1.414213563 * lam + (2 * zeta e + 0.00001) * 2.414213563 * lam) :
    Weights e lam := by
  have hq : √2 < (1.414213563 : ℝ) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hq' : 0 < √2 := by positivity
  have hl' : 1 < lam := by linarith
  have h1 : 0 < lam - 1 := sub_pos.mpr hl'
  have h2 : 0 < lam - √2 := sub_pos.mpr (hq.trans hl)
  have h3 : 0 < lam - 1.414213563 := sub_pos.mpr hl
  have ha : 0 < aStar e lam := div_pos (mul_pos hq' hz) h2
  have hb : 0 < bStar e lam := div_pos (by positivity) h1
  have ea : aStar e lam * (lam - √2) = √2 * zeta e := div_mul_cancel₀ _ h2.ne'
  have eb : bStar e lam * (lam - 1) = aStar e lam + 2 * zeta e :=
    div_mul_cancel₀ _ h1.ne'
  refine ⟨hq.trans hl, hl', ha, hb, ?_, ?_, ?_⟩
  · linarith only [ea]
  · linarith only [eb]
  · have hup : aStar e lam * (lam - 1.414213563) ≤ 1.414213563 * zeta e := by
      linarith only [ea, mul_le_mul_of_nonneg_left hq.le ha.le,
        mul_le_mul_of_nonneg_right hq.le hz.le]
    apply lt_of_mul_lt_mul_right _ h3.le
    apply lt_of_mul_lt_mul_right _ h1.le
    linarith only [hc, hup, congrArg (fun x => x * (lam - 1.414213563)) eb]

private theorem root_sound (e L : ℕ) (hz : 0 < z e) (hL : 1415 ≤ L)
    (hc : rootCheck (z e) L) : Weights (e / 1000) (L / 1000) := by
  have H : (1415 : ℝ) ≤ L := by exact_mod_cast hL
  have hz' := z_scale e hz
  apply root_bound
  · rw [hz']
    positivity
  · linarith only [H]
  · rw [hz']
    unfold rootCheck at hc
    have hc' := (Nat.cast_lt (α := ℝ)).mpr hc
    push_cast at hc'
    linarith only [hc']

open Six.CostLog

private def combo (f : ℕ → ℕ → ℕ) (x y a b c d : ℕ) : ℕ := x * f a b + y * f c d

private theorem combo_bounds (x y a b c d : ℕ) (hb : 0 < b) (hab : b ≤ a)
    (hd : 0 < d) (hcd : d ≤ c) :
    (combo lower x y a b c d : ℝ) / 1000000000000000000 ≤
        x / 1000 * log ((a : ℝ) / b) + y / 1000 * log ((c : ℝ) / d) ∧
    x / 1000 * log ((a : ℝ) / b) + y / 1000 * log ((c : ℝ) / d) ≤
        (combo upper x y a b c d : ℝ) / 1000000000000000000 := by
  obtain ⟨ha₁,ha₂⟩ := bounds hb hab
  obtain ⟨hc₁,hc₂⟩ := bounds hd hcd
  unfold combo
  push_cast
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha₁ (Nat.cast_nonneg (α := ℝ) x),
      mul_le_mul_of_nonneg_left hc₁ (Nat.cast_nonneg (α := ℝ) y)]
  · linarith only [mul_le_mul_of_nonneg_left ha₂ (Nat.cast_nonneg (α := ℝ) x),
      mul_le_mul_of_nonneg_left hc₂ (Nat.cast_nonneg (α := ℝ) y)]

private theorem two_bounds :
    (lower 2 1 : ℝ) / 1000000000000000 ≤ log 2 ∧
    log 2 ≤ (upper 2 1 : ℝ) / 1000000000000000 := by
  have h := bounds (a := 2) (b := 1) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
  exact h

private def ent (f : ℕ → ℕ → ℕ) (e d : ℕ) : ℕ := combo f e (d-e) d e d (d-e)

private def wt (f : ℕ → ℕ → ℕ) (e d L : ℕ) : ℕ := combo f d e L 1000 1000000 (z e)

/-- Input e, d and lam are in thousandths, u in ten-thousandths, W in billionths.
All four logarithmic inequalities have been cleared of denominators. -/
def check (e d lam u W : ℕ) : Bool :=
  decide (175 ≤ e ∧ e ≤ 400 ∧ 1000 < d ∧ 0 < z e ∧ z e < 1000000 ∧ 1415 ≤ lam ∧
    rootCheck (z e) lam ∧
    100001 * upper 2 1 < 100 * ent lower e d ∧
    ent upper e d * u < 2311000 * lower 2 1 ∧
    (1000 + d) * upper 2 1 < 2 * wt lower e d lam ∧
    1000000 * wt upper e d lam ≤ W * lower 2 1)

private theorem ent_sound {e d u : ℕ} (he : 0 < e) (hd : e < d)
    (lo : 100001 * upper 2 1 < 100 * ent lower e d)
    (hi : ent upper e d * u < 2311000 * lower 2 1) :
    1.00001 < tree (e / 1000) (d / 1000) ∧
    tree (e / 1000) (d / 1000) * (u / 10000) < 0.2311 := by
  have hn : 0 < d - e := by omega
  have heq : (d : ℝ) / 1000 - e / 1000 = ((d-e : ℕ) : ℝ) / 1000 := by
    rw [Nat.cast_sub hd.le, sub_div]
  have h := combo_bounds e (d-e) d e d (d-e) he hd.le hn (Nat.sub_le ..)
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have eq (a b : ℝ) : (a / 1000) / (b / 1000) = a / b := by
    rw [div_div_div_cancel_right₀ (by norm_num : (1000 : ℝ) ≠ 0)]
  unfold tree
  rw [heq, eq, eq]
  unfold ent at lo hi
  constructor
  · apply (lt_div_iff₀ hlog).mpr
    have l := (Nat.cast_lt (α := ℝ)).mpr lo
    push_cast at l
    linarith only [l, h.1, two_bounds.2]
  · rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hlog).mpr
    have l := (Nat.cast_lt (α := ℝ)).mpr hi
    push_cast at l
    linarith only [l, mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α := ℝ) u),
      two_bounds.1]

private theorem wt_sound {e d L W : ℕ} (hz : 0 < z e) (hz' : z e < 1000000) (hl : 1415 ≤ L)
    (lo : (1000 + d) * upper 2 1 < 2 * wt lower e d L)
    (hi : 1000000 * wt upper e d L ≤ W * lower 2 1) :
    (1 + d / 1000) / 2 < weight (e / 1000) (d / 1000) (L / 1000) ∧
    weight (e / 1000) (d / 1000) (L / 1000) ≤ W / 1000000000 := by
  have h := combo_bounds d e L 1000 1000000 (z e) (by decide) (by omega) hz hz'.le
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have heq : log (zeta (e / 1000)) = -log (1000000 / (z e : ℝ)) := by
    rw [z_scale e hz, ← Real.log_inv, inv_div]
  norm_num only [Nat.cast_ofNat] at h
  unfold weight
  rw [heq]
  unfold wt at lo hi
  constructor
  · apply (lt_div_iff₀ hlog).mpr
    have l := (Nat.cast_lt (α := ℝ)).mpr lo
    push_cast at l
    linarith only [l, h.1, two_bounds.2,
      mul_le_mul_of_nonneg_left two_bounds.2 (Nat.cast_nonneg (α := ℝ) d)]
  · apply (div_le_iff₀ hlog).mpr
    have l := (Nat.cast_le (α := ℝ)).mpr hi
    push_cast at l
    linarith only [l, h.2, mul_le_mul_of_nonneg_left two_bounds.1 (Nat.cast_nonneg (α := ℝ) W)]

theorem sound {e d lam u W : ℕ} (h : check e d lam u W = true) :
    Valid (e / 1000) (d / 1000) (lam / 1000) (u / 10000) (W / 1000000000) := by
  unfold check at h
  obtain ⟨he, he', hd, hz, hz', hl, hc, ht₁, ht₂, hw₁, hw₂⟩ := of_decide_eq_true h
  obtain ⟨het, het'⟩ := ent_sound (by omega) (by omega) ht₁ ht₂
  obtain ⟨hwt, hwt'⟩ := wt_sound hz hz' hl hw₁ hw₂
  have h₁ : (175 : ℝ) ≤ e := by exact_mod_cast he
  have h₂ : (e : ℝ) ≤ 400 := by exact_mod_cast he'
  have h₃ : (1000 : ℝ) < d := by exact_mod_cast hd
  have h₄ : (z e : ℝ) < 1000000 := by exact_mod_cast hz'
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_,
    root_sound e lam hz hl hc, het, het'.trans (by norm_num), hwt, hwt',
    by linarith only [het']⟩
  · rw [z_scale e hz]
    positivity
  · rw [z_scale e hz]
    linarith

/-- The direct fixed-letter start in §23 (lines 3235–3240).
The entropy test is run with 0.048 as a slight upper bound for 0.04795. -/
theorem opening :
    Valid 0.217 2.057 1.629 0.04795 2.354225171 ∧
    0.478 + 0.04795 * weight 0.217 2.057 1.629 < 0.591 ∧
    (1 + 2.057) / 2 < weight 0.217 2.057 1.629 := by
  have h := sound (show check 217 2057 1629 480 2354225171 = true by decide +kernel)
  have hv : Valid 0.217 2.057 1.629 0.04795 2.354225171 := by
    have h' := h.weaken_u (v := 0.04795) (by norm_num)
    norm_num at h' ⊢
    exact h'
  exact ⟨hv, by linarith only [hv.weight], hv.weight_low⟩

end Six.CostRoute
