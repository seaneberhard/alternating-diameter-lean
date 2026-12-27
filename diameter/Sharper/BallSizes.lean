import Faster.Main

/-!
Numerical inputs to the random grid and the passage from a fixed degree.
Use `large_ball` at radius n^(7/2) in the large-volume branch. For a
prefix of length p = j - 1 use the two components of `prefix_bounds` as the
range hypothesis in Nest.larger and the ratio bound in its error term.
The width can instead be any diverging w ≤ log n for which the ball
has log volume ≥ √n w log n. This allows thinner grids.
-/

noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
open scoped Topology

namespace Diameter250.Faster.Independent.BallSizes

variable {n u : ℕ} {S : Finset (A n)} {R w : ℝ}

def t (n : ℕ) := ⌈(n : ℝ) ^ (49/100 : ℝ)⌉₊
def grid (n : ℕ) (w : ℝ) := ⌊√(n : ℝ) * w / 2⌋₊
def radius (n : ℕ) := (n : ℝ) ^ (7/2 : ℝ)

structure Bounds {n : ℕ} (S : Finset (A n)) (R w : ℝ) (u : ℕ) : Prop where
  threshold : PastThreshold n (t n)
  tlog : (49/100 : ℝ) * log (n : ℝ) ≤ log (t n : ℝ)
  above : 8000 < t n
  fit : 2 * t n ≤ u
  third : 3 * u ≤ n
  lower : w / 4 ≤ (u : ℝ) / √(n : ℝ)
  upper : (u : ℝ) / n ≤ (n : ℝ) ^ (-(1/4 : ℝ))
  prefix_bounds : ∀ p : ℕ, 0 < p → p ≤ t n →
    Nest.Range n 8000 p u 7999 ∧ (p : ℝ) / u ≤ (n : ℝ) ^ (-(1/100 : ℝ))
  matching : (n : ℝ) ^ u / (ball S R).card ≤ (n : ℝ) ^ (-(20 : ℝ))

/-- The exact logarithmic budget for the fibre collision estimate. -/
theorem fibre_budget (hn : Room n) :
    (n : ℝ) ^ u / (ball S R).card ≤ (n : ℝ) ^ (-(20 : ℝ)) ↔
      ((u : ℝ) + 20) * log (n : ℝ) ≤ volume S R := by
  have hp := hn.pos
  have hb := Vtlean.NonVN.card_pos S R
  unfold volume
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_div (by positivity) hb.ne', log_pow, log_rpow hp]
  constructor <;> intro h <;> linarith only [h]

private lemma target (hn : Room n) :
    8000 < t n ∧ (49/100 : ℝ) * log (n : ℝ) ≤ log (t n : ℝ) ∧
    (t n : ℝ) ≤ 2 * (n : ℝ) ^ (49/100 : ℝ) ∧ (t n : ℝ) ≤ √(n : ℝ) ∧
    10 ^ 6 * log (n : ℝ) ^ 2 ≤ (t n : ℝ) * log (t n : ℝ) := by
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have wide : (10 : ℝ)^6 ≤ log (n : ℝ)^8 :=
    (show (10 : ℝ)^6 ≤ log (n : ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ L (by decide))
  have big : 10000 ≤ log (n : ℝ)^10 := hn.L.trans (le_self_pow₀ L (by decide))
  have low : (n : ℝ) ^ (49/100 : ℝ) ≤ t n := Nat.le_ceil _
  have one : 1 ≤ (n : ℝ) ^ (49/100 : ℝ) := one_le_rpow hn.one.le (by norm_num)
  have top : (t n : ℝ) ≤ 2 * (n : ℝ) ^ (49/100 : ℝ) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans (by linarith only [one])
  have pol : log (n : ℝ)^10 ≤ (t n : ℝ) :=
    hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans low)
  have tlog : (49/100 : ℝ) * log (n : ℝ) ≤ log (t n : ℝ) := by
    rw [← log_rpow hn.pos]
    exact log_le_log (rpow_pos_of_pos hn.pos _) low
  refine ⟨?_, tlog, top, ?_, ?_⟩
  · exact_mod_cast (show (8000 : ℝ) < (t n : ℝ) by linarith only [big, pol])
  · rw [sqrt_eq_rpow]
    exact top.trans ((mul_le_mul_of_nonneg_right (by linarith only [big] : 2 ≤ log (n : ℝ)^10)
      (zero_le_one.trans one)).trans (hn.power (by norm_num)))
  · apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg (t n))
      (show 1 ≤ log (t n : ℝ) by linarith only [tlog, hn.L]))
    linarith only [pol, mul_le_mul_of_nonneg_right wide (sq_nonneg (log (n : ℝ)))]

/-- Works at any radius. The only volume input is the budget for the grid. -/
theorem of_budget (hn : Room n) (lo : 8 ≤ w) (hi : w ≤ log (n : ℝ))
    (hvol : ((grid n w : ℝ) + 20) * log (n : ℝ) ≤ volume S R) :
    Bounds S R w (grid n w) := by
  have hp := hn.pos
  have hs : 0 < √(n : ℝ) := by positivity
  have hw : 0 ≤ w := by linarith only [lo]
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have big : 1 ≤ √(n : ℝ) := by
    rw [sqrt_eq_rpow]
    exact one_le_rpow hn.one.le (by norm_num)
  have f : (grid n w : ℝ) ≤ √(n : ℝ) * w / 2 := Nat.floor_le (by positivity)
  have g : √(n : ℝ) * w / 2 < (grid n w : ℝ) + 1 := Nat.lt_floor_add_one _
  have wide := mul_le_mul_of_nonneg_left lo hs.le
  have base : 2 * √(n : ℝ) ≤ (grid n w : ℝ) := by linarith only [g, wide, big]
  have env : 3 * (grid n w : ℝ) ≤ log (n : ℝ) ^ 10 * √(n : ℝ) := by
    have large : 2 ≤ log (n : ℝ)^9 :=
      (show 2 ≤ log (n : ℝ) by linarith only [hn.L]).trans (le_self_pow₀ L (by decide))
    have h : 2 * log (n : ℝ) ≤ log (n : ℝ)^10 := by
      linarith only [mul_le_mul_of_nonneg_right large hn.plus.le]
    linarith only [f, mul_le_mul_of_nonneg_left hi hs.le,
      mul_le_mul_of_nonneg_right h hs.le, mul_nonneg hn.plus.le hs.le]
  rw [sqrt_eq_rpow] at env
  have third : 3 * grid n w ≤ n := by
    have b := hn.power (by norm_num : (1 : ℝ)/2 + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    exact_mod_cast (env.trans b)
  obtain ⟨above, tl, top, bound, wideT⟩ := target hn
  have fit : 2 * t n ≤ grid n w := by
    exact_mod_cast (show 2 * (t n : ℝ) ≤ (grid n w : ℝ) by linarith only [base, bound])
  refine ⟨⟨by omega, by omega, wideT⟩, tl, above, fit, third, ?_, ?_, ?_,
    (fibre_budget hn).mpr hvol⟩
  · apply (le_div_iff₀ hs).mpr
    linarith only [g, wide, big]
  · apply (div_le_iff₀ hp).mpr
    rw [← rpow_add_one hp.ne']
    have b := hn.power (by norm_num : (1 : ℝ)/2 + 1/10^12 ≤ -(1/4 : ℝ) + 1)
    linarith only [env, b, Nat.cast_nonneg (α := ℝ) (grid n w)]
  · intro p hpos hle
    have hn' := hn.size
    refine ⟨⟨by omega, by omega, hpos, by omega, by omega, by decide⟩, ?_⟩
    apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < grid n w))).mpr
    apply (Nat.cast_le.mpr hle).trans
    apply top.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left base (rpow_pos_of_pos hp _).le)
    rw [sqrt_eq_rpow, mul_left_comm, ← rpow_add hp]
    norm_num

/-- A convenient sufficient volume estimate with the floor loss included. -/
theorem of_width (hn : Room n) (lo : 8 ≤ w) (hi : w ≤ log (n : ℝ))
    (hvol : √(n : ℝ) * w * log (n : ℝ) ≤ volume S R) :
    Bounds S R w (grid n w) := by
  apply of_budget hn lo hi
  have hw : 0 ≤ w := by linarith only [lo]
  have f : (grid n w : ℝ) ≤ √(n : ℝ) * w / 2 := Nat.floor_le (by positivity)
  have b : 10 ≤ √(n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have h : (10000 : ℝ) ≤ n := by exact_mod_cast hn.size
    linarith only [h]
  apply le_trans _ hvol
  apply mul_le_mul_of_nonneg_right _ hn.plus.le
  linarith only [f, mul_le_mul b lo (by norm_num) (by positivity)]

/-- The sizes in the paper, for the actual ball at radius n^(7/2). -/
theorem large_ball (hn : Room n)
    (hvol : √(n : ℝ) * log (n : ℝ)^2 ≤ volume S (radius n)) :
    Bounds S (radius n) (log (n : ℝ)) (grid n (log (n : ℝ))) := by
  apply of_width hn (by linarith only [hn.L]) le_rfl
  rwa [mul_assoc, ← sq]

variable (B : ∀ n : ℕ, Finset (A n)) (r : ℕ → ℝ)

def relativeVolume (n : ℕ) : ℝ :=
  volume (B n) (r n) / (√(n : ℝ) * log (n : ℝ))

def width (n : ℕ) : ℝ := min (relativeVolume B r n) (log (n : ℝ))

/-- In particular take r = radius. The grid, the negligible probability of
coinciding words and the entire prefix range still work for any log volume
growing faster than √n log n. -/
theorem adaptive (h : Tendsto (relativeVolume B r) atTop atTop) :
    ∃ u : ℕ → ℕ,
      (∀ᶠ n in atTop, Bounds (B n) (r n) (width B r n) (u n)) ∧
      Tendsto (fun n => (u n : ℝ) / √(n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (u n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => ((ball (B n) (r n)).card : ℝ) / (n : ℝ) ^ (u n)) atTop atTop := by
  let u (n : ℕ) := grid n (width B r n)
  have hw : Tendsto (width B r) atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [tendsto_atTop.mp h c, eventually_log c] with n h₁ h₂
    exact le_min h₁ h₂
  have ready : ∀ᶠ n in atTop, Bounds (B n) (r n) (width B r n) (u n) := by
    filter_upwards [eventually_room, tendsto_atTop.mp hw 8] with n hn hw'
    apply of_width hn hw' (min_le_right _ _)
    have pos : 0 < √(n : ℝ) * log (n : ℝ) := mul_pos (sqrt_pos_of_pos hn.pos) hn.plus
    rw [mul_comm (√(n : ℝ)), mul_assoc]
    exact (le_div_iff₀ pos).mp (min_le_left (relativeVolume B r n) (log (n : ℝ)))
  refine ⟨u, ready, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono' atTop ?_ (hw.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    filter_upwards [ready] with n b using b.lower
  · have lim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ lim
    filter_upwards [ready] with n b using b.upper
  · have lim : Tendsto (fun n : ℕ => (n : ℝ) ^ (20 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 20)).comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ lim
    filter_upwards [eventually_room, ready] with n hn b
    have hp := hn.pos
    have hb := Vtlean.NonVN.card_pos (B n) (r n)
    have m := b.matching
    rw [rpow_neg hp.le, le_inv_comm₀ (by positivity) (by positivity), inv_div] at m
    exact m

/-- This scale of log volume is necessary if one pays for the restriction
fibres by counting all n^u possible images. No claim of necessity is made
for an argument using the actual number of distinct restrictions. -/
theorem necessary (u : ℕ → ℕ) (growth : Tendsto (fun n => (u n : ℝ) / √(n : ℝ)) atTop atTop)
    (pay : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (u n) ≤ (ball (B n) (r n)).card) :
    Tendsto (relativeVolume B r) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ growth
  filter_upwards [eventually_room, pay] with n hn h
  have hs := sqrt_pos_of_pos hn.pos
  have a := log_le_log (pow_pos hn.pos (u n)) h
  rw [log_pow] at a
  unfold relativeVolume volume
  rw [le_div_iff₀ (mul_pos hs hn.plus), ← mul_assoc, div_mul_cancel₀ _ hs.ne']
  exact a

/-- The pair law fits inside the first ball, and the restriction
resampling differences are eligible for the support hypothesis. -/
theorem radii (hn : Room n) :
    180 * (n : ℝ)^3 * log (n : ℝ)^2 ≤ radius n ∧
    2 * radius n ≤ (n : ℝ)^4 / (12800 * log (n : ℝ)^2) := by
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have h : 25600 ≤ log (n : ℝ)^8 :=
    (show 25600 ≤ log (n : ℝ) by linarith only [hn.long]).trans (le_self_pow₀ L (by decide))
  have scale : 25600 * log (n : ℝ)^2 ≤ log (n : ℝ)^10 := by
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (log (n : ℝ)))]
  have hp := hn.pos
  have hl := hn.plus
  unfold radius
  constructor
  · have a := hn.power (by norm_num : (3 : ℝ) + 1/10^12 ≤ 7/2)
    rw [rpow_ofNat] at a
    have small : 180 * log (n : ℝ)^2 ≤ log (n : ℝ)^10 := by
      linarith only [scale, sq_nonneg (log (n : ℝ))]
    linarith only [a, mul_le_mul_of_nonneg_right small (show 0 ≤ (n : ℝ)^3 by positivity)]
  · apply (le_div_iff₀ (by positivity)).mpr
    have a := hn.power (by norm_num : (7 : ℝ)/2 + 1/10^12 ≤ 4)
    rw [rpow_ofNat] at a
    linarith only [a, mul_le_mul_of_nonneg_right scale (rpow_pos_of_pos hp (7/2)).le]

/-- The sequential contradiction may use arbitrarily slowly growing
width. Once that argument gives the diameter conclusion P for every such
sequence, one sufficiently large *constant* multiplying √n log n suffices.
This is a quantifier reduction, with the sequential conclusion explicit. -/
theorem fixed_threshold (P : ∀ n : ℕ, Finset (A n) → Prop)
    (seq : ∀ (N : ℕ → ℕ) (D : ∀ i, Finset (A (N i))), Tendsto N atTop atTop →
      (∀ i, Bounds (D i) (radius (N i)) ((i : ℝ) + 8) (grid (N i) ((i : ℝ) + 8))) →
      ∀ᶠ i in atTop, P (N i) (D i)) :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset (A n),
      √(n : ℝ) * C * log (n : ℝ) ≤ volume S (radius n) → P n S := by
  by_contra bad
  have pick : ∀ i : ℕ, ∃ n : ℕ, ∃ S : Finset (A n),
      i ≤ n ∧ Bounds S (radius n) ((i : ℝ) + 8) (grid n ((i : ℝ) + 8)) ∧ ¬ P n S := by
    intro i
    have hi : 8 ≤ (i : ℝ) + 8 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    by_contra no_witness
    apply bad
    refine ⟨(i : ℝ) + 8, hi, ?_⟩
    filter_upwards [eventually_room, eventually_ge_atTop i, eventually_log ((i : ℝ) + 8)]
      with n hn ge large
    intro S vol
    by_contra hfail
    exact no_witness ⟨n, S, ge, of_width hn hi large vol, hfail⟩
  choose N witness using pick
  choose D cert using witness
  have inc : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro d
    filter_upwards [eventually_ge_atTop d] with i hi using hi.trans (cert i).1
  obtain ⟨i, hi⟩ := (seq N D inc (fun i => (cert i).2.1)).exists
  exact (cert i).2.2 hi


end Diameter250.Faster.Independent.BallSizes
end
