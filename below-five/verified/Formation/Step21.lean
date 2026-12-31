import Formation.Step20
import Improved.FastTrace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Abel
import Six.TraceChebyshev
import Six.TraceRegular

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CostOpening.lean -/
/-!
The opening, starting and final costs of Section 23 of short-conjugates.tex
(lines 3211–3244 and 3292–3299). The estimates for the five logarithms
use the positive Taylor sum for exp at one eighth of the argument.
-/

namespace Six.CostOpening

noncomputable section

/-- The price function in lines 568–569, in the form used in check-section-23.py. -/
def P (x : ℝ) : ℝ := 0.500001 + x/2 - 1.000001 * Real.log x

theorem P_eq (x : ℝ) :
    P x = 0.500001 + x/2 + 1.000001 * Real.log (1/x) := by
  rw [P, one_div, Real.log_inv, mul_neg, sub_eq_add_neg]

private def taylor (y : ℝ) : ℝ :=
  1 + y + y ^ 2/2 + y ^ 3/6 + y ^ 4/24 + y ^ 5/120 + y ^ 6/720

private theorem taylor_le_exp {y : ℝ} (hy : 0 ≤ y) : taylor y ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

private theorem bound {x t p : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (h : 1/x < taylor (t/8) ^ 8)
    (hp : 0.500001 + x/2 + 1.000001 * t ≤ p) : P x < p := by
  have hlog : Real.log (1/x) < t := by
    apply (Real.log_lt_iff_lt_exp (by positivity)).2
    calc
      _ < taylor (t/8) ^ 8 := h
      _ ≤ Real.exp (t/8) ^ 8 := pow_le_pow_left₀ (by unfold taylor; positivity)
        (taylor_le_exp (by positivity)) _
      _ = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  rw [P_eq]
  linarith only [hlog, hp]

theorem first_volume : P 0.022 < 4.33 :=
  bound (t := 3.817) (by norm_num) (by norm_num) (by norm_num [taylor]) (by norm_num)

theorem first_fixed : P 0.03995 < 3.741 :=
  bound (t := 3.2205) (by norm_num) (by norm_num) (by norm_num [taylor]) (by norm_num)

theorem exact_volume : P 0.05295 < 3.468 :=
  bound (t := 2.939) (by norm_num) (by norm_num) (by norm_num [taylor]) (by norm_num)

theorem second_volume : P 0.0107 < 5.043 :=
  bound (t := 4.53759) (by norm_num) (by norm_num) (by norm_num [taylor]) (by norm_num)

theorem terminal_volume : P 0.125 < 2.6425 :=
  bound (t := 2.0795) (by norm_num) (by norm_num) (by norm_num [taylor]) (by norm_num)

/-- The old exact tree (line 2469), used again at line 3213. -/
theorem exact_tree :
    (1.30 * Real.log 1.30 - 0.30 * Real.log 0.30 -
      (1.30 - 0.30) * Real.log (1.30 - 0.30)) / Real.log 2 > 1 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 10 * 0.30 ^ 3)
    (by norm_num : (2 : ℝ) ^ 10 * 0.30 ^ 3 < 1.30 ^ 13)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
    Real.log_pow] at h
  rw [gt_iff_lt, lt_div_iff₀ (Real.log_pos (by norm_num)),
    show (1.30 : ℝ) - 0.30 = 1 by norm_num, Real.log_one]
  norm_num at h ⊢
  linarith

/-- Exponents in the two opening tests, exact routes and exchange, lines 3211–3226. -/
structure OpeningBounds : Prop where
  movement : (5.20 : ℝ) + 1 < 6.22
  volume : 1.85 + P 0.022 < 6.18
  fixed : 1.85 + 0.629 + P 0.03995 < 6.22
  exactSupply : 0.05295 < (0.05296 : ℝ) ∧ (0.05296 : ℝ) < 2 * 0.5265 - 1
  smallNodes : (0.05295 : ℝ) * 0.30 < 0.016
  exactIncrease : (0.4735 : ℝ) + 0.05295 * (3.3/0.7 - 1) < 0.672
  exactPrice : 2.07 + 0.672 + P 0.05295 < 6.21
  secondSupply : 0.0107 < (0.0108 : ℝ) ∧ (0.0108 : ℝ) = 2 * 0.5054 - 1
  secondIncrease : (0.0107 : ℝ) * (16/3 - 1) < 0.047
  secondPrice : 1.125 + 0.047 + P 0.0107 < 6.215
  exchange : 2 * (0.5054 : ℝ) * 0.00385/0.0039 < 0.999
  exchangeRadius : (1.01215 : ℝ) + 0.107 < 1.125
  exchangeLaw : (1.01215 : ℝ) + 0.05365 < 1.066
  powers : (1.066 : ℝ) + 1 < 2.07

theorem opening : OpeningBounds := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · linarith only [first_volume]
  · linarith only [first_fixed]
  · linarith only [exact_volume]
  · linarith only [second_volume]

/-- The power in the trace argument can still be raised above the linear scale
(lines 2116–2123 and 3228). -/
theorem trace_power_margin {x : ℝ} (hx : 0.014 ≤ x) (hx' : x ≤ 0.24) :
    1.5 < 2.000002 * Real.log (1/x) := by
  have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1/x by
    have : 0 < x := by linarith
    positivity)
  rw [one_div, inv_inv] at h
  rw [one_div]
  linarith

theorem trace_power {x : ℝ} (hx : 0.014 ≤ x) (hx' : x ≤ 0.24) :
    1 < 2.000002 * Real.log (1/x) := by
  linarith only [trace_power_margin hx hx']

/-- Promotion stopping exponent of lines 3230–3234. -/
def T (y : ℝ) : ℝ := 0.44 + 19.25 * 0.0158 + 12.3*y - 0.2278

theorem T_mono : Monotone T := by
  intro x y h
  unfold T
  linarith

/-- Numerical hypotheses for the trace, promotion and incidence arguments.
The routing bound 0.591 is accounted for separately. -/
structure StartBounds : Prop where
  traceFloor : (1.626 : ℝ) + 0.5 + 8.187/2 = 6.2195
  traceSlack : (6.219 : ℝ) < 6.2195
  displacement : 2 * (2.58 : ℝ) + 3 < 8.187
  movementSlack : (2.52 : ℝ) < 2.58
  volumeStop : (0.0158 : ℝ) < 0.0162
  highStop : T 0.0158 = 0.71069
  lowStop : T 0.0105 = 0.6455
  projection : (0.04795 : ℝ) * 0.217 < 0.0105
  bothFixed : max (T 0.0158 + 0.591) (T 0.0105 + 0.655) < 1.302
  volumeStart : T 0.0158 + 0.0158/2 < 0.71865
  fixedStart : (1.302 : ℝ) + 0.04795/2 < 1.326
  secondSlack : (1.326 : ℝ) < 1.329
  powerBlock : (0.808 : ℝ) * 0.000003 < 0.0005 * 0.0147
  incidence : (0.808 : ℝ) < 2 * 0.95 - 1
  intersection : 2 * (0.808 : ℝ) - 1 = 0.616

theorem starts : StartBounds := by
  constructor <;> norm_num [T, max_lt_iff]

/-- Both fixed-letter stops, allowing an arbitrary initial level below the
volume threshold and any increase satisfying the appropriate route estimate. -/
theorem fixed_stop {y inc : ℝ} (hy : y ≤ 0.0158)
    (hsmall : y < 0.0105 → inc ≤ 0.655)
    (hlarge : 0.0105 ≤ y → inc ≤ 0.591) :
    T y + inc < 1.302 := by
  rcases lt_or_ge y 0.0105 with h | h
  · exact lt_of_le_of_lt (add_le_add (T_mono h.le) (hsmall h)) (max_lt_iff.mp starts.bothFixed).2
  · exact lt_of_le_of_lt (add_le_add (T_mono hy) (hlarge h)) (max_lt_iff.mp starts.bothFixed).1

theorem final_price : 1.626 + 2.011 + P 0.125 - 0.125/2 < (6.217 : ℝ) := by
  linarith only [terminal_volume]

theorem final_obstruction {s : ℝ} (hs : s ≤ 2.011)
    (h : 6.219 ≤ 1.626 + s + P 0.125 - 0.125/2) : False := by
  linarith only [hs, h, final_price]

theorem fixed_obstruction {s x : ℝ} (hs : 1.626 + s + P x < 6.218)
    (h : 6.219 ≤ 1.626 + s + P x) : False := by
  linarith only [hs, h]

open Filter

/-- Full cost before absorption of the factor two in the opening volume test
(lines 581–589). The cutoff includes all four opening targets. -/
def volumeCost (x : ℝ) : ℝ :=
  (1.0000001 + (x + 2.000002 * Real.log (1 / (x - 0.0000000002)) +
    0.0000001))/2 + 0.0000001

theorem volume_slack {x : ℝ} (hx : 0.0107 ≤ x) :
    0.0000006 + volumeCost x < P x := by
  have hx0 : 0 < x := by linarith
  have ha : 0 < x - 0.0000000002 := by linarith
  have hr : x / (x - 0.0000000002) < 1.0000001 := by
    rw [div_lt_iff₀ ha]
    linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 ha)
  rw [Real.log_div hx0.ne' ha.ne'] at h
  rw [P, volumeCost, one_div, Real.log_inv]
  linarith

/-- The fixed factor in the covering estimate is absorbed uniformly for all
the opening targets. -/
theorem volume_conversion :
    ∀ᶠ n : ℕ in atTop, ∀ {x r : ℝ}, 0.0107 ≤ x → 0 ≤ r →
      2 * r * (n : ℝ) ^ volumeCost x ≤ r * (n : ℝ) ^ P x := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (0.0000006 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0000006)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually (eventually_ge_atTop 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with n h₂ hn
  intro x r hx hr
  have h₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  rw [mul_comm 2 r, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  calc
    _ ≤ (n : ℝ) ^ (0.0000006 : ℝ) * (n : ℝ) ^ volumeCost x :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ (n : ℝ) ^ P x := by
      rw [← Real.rpow_add h₀]
      exact Real.rpow_le_rpow_of_exponent_le hn.le (volume_slack hx).le

/-- Dimension estimate for the trace on the complement of constants in the
alternating group, lines 2102–2104 and 2119–2123. -/
theorem trace_dimension {n M d : ℕ} (hd : 0 < d) (hd' : 2*d ≤ n.factorial)
    (hM : (n : ℝ) * Real.log n ≤ (M : ℝ)) :
    Real.log (2 * (d : ℝ)) ≤ 2 * (M : ℝ) := by
  have hc : 2 * (d : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast hd'.trans n.factorial_le_pow
  have h := Real.log_le_log (by positivity) hc
  rw [Real.log_pow] at h
  linarith [Nat.cast_nonneg (α := ℝ) M]

/-- Pass from the trace estimate to a lower bound on the price. Here m is
the exponent of the preliminary power, x for a family and zero for a walk.
The constant six is absorbed uniformly in all remaining parameters. -/
theorem trace_floor :
    ∀ᶠ n : ℕ in atTop, ∀ {N M : ℕ} {s σ m x : ℝ},
      (n : ℝ) ^ (8.187 : ℝ) ≤ (N : ℝ) →
      (N : ℝ) ≤ 6 * s^2 * (M : ℝ) → 0 ≤ s → s ≤ (n : ℝ)^σ →
      (M : ℝ) ≤ (n : ℝ) ^ (m + 2.000002 * Real.log (1/x) + 0.000001) →
      6.219 ≤ 1.626 + σ + P x - x/2 + m/2 := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (0.001 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually (eventually_ge_atTop 6),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with n h₆ hn
  intro N M s σ m x hN htrace hs hs' hM
  have h₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have h : (n : ℝ) ^ (8.187 : ℝ) ≤ (n : ℝ) ^ (0.001 + (σ + σ) +
      (m + 2.000002 * Real.log (1/x) + 0.000001)) := by
    rw [Real.rpow_add h₀, Real.rpow_add h₀, Real.rpow_add h₀, ← sq]
    refine hN.trans (htrace.trans ?_)
    exact mul_le_mul (mul_le_mul h₆ (pow_le_pow_left₀ hs hs' 2) (sq_nonneg _) (by positivity))
      hM (by positivity) (by positivity)
  rw [Real.rpow_le_rpow_left_iff hn] at h
  rw [P_eq]
  linarith

theorem trace_floor_volume :
    ∀ᶠ n : ℕ in atTop, ∀ {N M : ℕ} {s σ x : ℝ},
      (n : ℝ) ^ (8.187 : ℝ) ≤ (N : ℝ) →
      (N : ℝ) ≤ 6 * s^2 * (M : ℝ) → 0 ≤ s → s ≤ (n : ℝ)^σ →
      (M : ℝ) ≤ (n : ℝ) ^ (x + 2.000002 * Real.log (1/x) + 0.000001) →
      6.219 ≤ 1.626 + σ + P x := by
  filter_upwards [trace_floor] with n h
  intro N M s σ x hN htrace hs hs' hM
  simpa only [sub_add_cancel] using h hN htrace hs hs' hM

theorem trace_floor_walk :
    ∀ᶠ n : ℕ in atTop, ∀ {N M : ℕ} {s σ x : ℝ},
      (n : ℝ) ^ (8.187 : ℝ) ≤ (N : ℝ) →
      (N : ℝ) ≤ 6 * s^2 * (M : ℝ) → 0 ≤ s → s ≤ (n : ℝ)^σ →
      (M : ℝ) ≤ (n : ℝ) ^ (2.000002 * Real.log (1/x) + 0.000001) →
      6.219 ≤ 1.626 + σ + P x - x/2 := by
  filter_upwards [trace_floor] with n h
  intro N M s σ x hN htrace hs hs' hM
  simpa only [zero_div, add_zero] using
    h (m := 0) (x := x) hN htrace hs hs' (by simpa only [zero_add] using hM)

/-- At every test size we can raise the mixing power to at least the ceiling
of n log n without violating its upper bound (lines 2119–2123). -/
theorem trace_raise :
    ∀ᶠ n : ℕ in atTop, ∀ {M : ℕ} {m x : ℝ}, 0 ≤ m → 0.014 ≤ x → x ≤ 0.24 →
      (M : ℝ) ≤ (n : ℝ) ^ (m + 2.000002 * Real.log (1/x) + 0.000001) →
      ∃ M' : ℕ, M ≤ M' ∧ (n : ℝ) * Real.log n ≤ (M' : ℝ) ∧
        (M' : ℝ) ≤ (n : ℝ) ^ (m + 2.000002 * Real.log (1/x) + 0.000001) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (0.25 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.25)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually (eventually_ge_atTop 4),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with n hp hn
  intro M m x hm hx hx' hM
  have h₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hL := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) ^ (0.25 : ℝ) by positivity)
  rw [Real.log_rpow h₀] at hL
  have hc : Real.log n + 1 ≤ (n : ℝ) ^ ((0.25 : ℝ) + 0.25) := by
    rw [Real.rpow_add h₀]
    linarith only [hL, mul_le_mul_of_nonneg_right hp
      (show 0 ≤ (n : ℝ) ^ (0.25 : ℝ) by positivity)]
  refine ⟨max M ⌈(n : ℝ) * Real.log n⌉₊, le_max_left _ _,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)), ?_⟩
  rw [Nat.cast_max]
  apply max_le hM
  have hl : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg h₀.le (Real.log_nonneg hn.le)
  refine (Nat.ceil_lt_add_one hl).le.trans ?_
  calc
    _ ≤ (n : ℝ) * (Real.log n + 1) := by linarith only [hn]
    _ ≤ (n : ℝ) * (n : ℝ) ^ ((0.25 : ℝ) + 0.25) := mul_le_mul_of_nonneg_left hc h₀.le
    _ = (n : ℝ) ^ ((1 : ℝ) + (0.25 + 0.25)) := by rw [Real.rpow_add h₀ 1, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le (by
      linarith only [trace_power_margin hx hx', hm])

end

end Six.CostOpening
end

section
/- Six/PowerPrice.lean -/
/-! The two trace tests of §17 with the new choices in §23. We allow a loss
of 2 × 10⁻¹⁰ in the tuple exponent and explicit padding of the last power. -/
noncomputable section
open Real Diameter250
namespace Six.PowerPrice

def price (x : ℝ) : ℝ := 2.000002 * log (1/x)
def pad (n : ℕ) : ℕ := ⌈(n : ℝ) * log (n:ℝ)⌉₊
variable {n t m q r : ℕ} {x a d : ℝ}

lemma price_loss (hx : 0.014 ≤ x) :
    price (x - 0.0000000002) ≤ price x + 0.000001 := by
  have p : 0 < x := by linarith
  have y : 0 < x - 0.0000000002 := by linarith
  have l := log_le_sub_one_of_pos (div_pos p y)
  have h : x / (x - 0.0000000002) ≤ 1.0000001 := by
    apply (div_le_iff₀ y).mpr
    linarith
  rw [log_div p.ne' y.ne'] at l
  unfold price
  rw [one_div, one_div, log_inv, log_inv]
  linarith

lemma pad_le (hn : Room n) :
    (pad n : ℝ) ≤ (n:ℝ) ^ (1.0001:ℝ) := by
  have h := hn.long
  have h1 : 1 < log (n:ℝ) := by linarith only [h]
  have h2 := pow_le_pow_right₀ h1.le (by decide : 2 ≤ (10:ℕ))
  have h3 : log (n:ℝ) + 1 ≤ log (n:ℝ) ^ 10 := by
    apply le_trans _ h2
    nlinarith only [show 2 ≤ log (n:ℝ) by linarith only [h]]
  have lp := hn.plus
  apply (Nat.ceil_lt_add_one (mul_nonneg hn.pos.le lp.le)).le.trans
  apply le_trans _ (hn.power (x := 1) (y := 1.0001) (by norm_num))
  rw [rpow_one]
  linarith only [hn.one, mul_le_mul_of_nonneg_right h3 hn.pos.le]

/-- Cost of climbing from tuple level t and taking r further factors. -/
theorem power (hn : Room n) (hx : 0.014 ≤ x) (hx' : x ≤ 0.24)
    (ha : 0 ≤ a) (hm : (m:ℝ) ≤ (n:ℝ)^(a + 0.0001))
    (hl : (x - 0.0000000002) * log (n:ℝ) ≤ log (t:ℝ))
    (hr : 6 * (r:ℝ) * (2 + 10^14) ≤ (n:ℝ) ^ (0.0001:ℝ))
    (steps : log ((q:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) +
      2000002/1000000 * log (n:ℝ) * (log (log n) - log (log t))) :
    6 * (↑((q + pad n)*r) : ℝ) ≤ (n:ℝ) ^ (a + price x + 0.0003) := by
  have hp := hn.pos
  have lp := hn.plus
  have y : 0 < x - 0.0000000002 := by linarith only [hx]
  have D : 2.000002 * (log (log (n:ℝ)) - log (log (t:ℝ))) ≤
      price x + 0.000001 := by
    have z := log_le_log (mul_pos y lp) hl
    rw [log_mul y.ne' lp.ne'] at z
    apply le_trans _ (price_loss hx)
    unfold price
    rw [one_div, log_inv]
    linarith only [z]
  have core : (q:ℝ) ≤ ((m:ℝ)+10^14) * (n:ℝ)^(price x + 0.000001) := by
    apply le_trans (show (q:ℝ) ≤ q + 10^14 by linarith)
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_rpow hp]
    linarith only [steps, mul_le_mul_of_nonneg_left D lp.le]
  have m1 := Real.one_le_rpow hn.one.le (show 0 ≤ a + 0.0001 by linarith)
  have cost : (q:ℝ) ≤ (1+10^14) * (n:ℝ)^(a + price x + 0.0002) := by
    apply core.trans
    have mm : (m:ℝ) + 10^14 ≤ (1+10^14) * (n:ℝ)^(a+0.0001) := by
      linarith only [hm,m1]
    apply (mul_le_mul_of_nonneg_right mm (rpow_pos_of_pos hp (price x + 0.000001)).le).trans
    rw [mul_assoc, ← rpow_add hp]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hn.one.le (by linarith)) (by positivity)
  have pad' : (pad n:ℝ) ≤ (n:ℝ)^(a + price x + 0.0002) := by
    apply (pad_le hn).trans
    apply rpow_le_rpow_of_exponent_le hn.one.le
    have h : 1 < price x := CostOpening.trace_power hx hx'
    linarith
  rw [Nat.cast_mul,Nat.cast_add]
  calc
    _ = 6 * (r:ℝ) * (q + (pad n:ℝ)) := by ring
    _ ≤ 6 * r * ((2 + 10^14) * (n:ℝ) ^ (a + price x + 0.0002)) :=
      mul_le_mul_of_nonneg_left (by linarith only [cost,pad']) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply (mul_le_mul_of_nonneg_right hr (rpow_pos_of_pos hp _).le).trans
      rw [← rpow_add hp, show (0.0001:ℝ) + (a + price x + 0.0002) =
        a + price x + 0.0003 by ring]

theorem obstruct (hn : Room n) {M : ℕ}
    (up : 6 * (M:ℝ) ≤ (n:ℝ)^(a + price x + 0.0003))
    (down : (n:ℝ) ^ (8.187:ℝ) ≤ 6 * ((n:ℝ)^(d + 0.0001))^2 * M) :
    6.219 ≤ 1.626 + d + CostOpening.P x + (a-x)/2 := by
  have e : (8.187:ℝ) ≤ 2*(d + 0.0001) + (a + price x + 0.0003) := by
    apply (strictMono_rpow_of_base_gt_one hn.one).le_iff_le.mp
    rw [rpow_add hn.pos, mul_comm (2:ℝ), rpow_mul hn.pos.le, rpow_two]
    apply down.trans
    rw [mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left up (sq_nonneg _)
  rw [CostOpening.P_eq]
  unfold price at e
  linarith only [e]

end Six.PowerPrice
end
end

section
/- Improved/Factor.lean -/
/-!
# A sequence of consecutive-power comparisons

Round the current length up to a multiple of 255, then add one 255th.
Adding a fixed 65536 to the length pays all the rounding costs.
-/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN Matrix
namespace Diameter250.Fast
variable {n t v h m u : ℕ} {a p : ℝ} {ν : Law (Perm (Fin n))}

lemma collision_power (pd : PositiveDefinite ν) (t u : ℕ) :
    collisions t (ν^u) = fixedTuples t ((ν^2)^u) := by
  rw [collisions_eq_fixedTuples,fixedTuples_eq_tr,fixedTuples_eq_tr,tr,tr,
    transform_symmetrize,←pow_mul, mul_comm 2 u,pow_mul,sq (ν^u),map_mul]
  rw [((pd.pow u) (UnitaryRep.tuples n t)).1.eq]

def longer (m : ℕ) := 256*((m+254)/255)

lemma lift_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n) (pd : PositiveDefinite ν)
    (mix : Mixes (ν^m) t) : Mixes (ν^(longer m)) v := by
  let k := (m+254)/255
  have before : Mixes (ν^(k*255)) t := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k*255 by unfold k;omega)
    rw [hj,pow_add]
    exact mix.mul_right _
  have old := before.collisions_le
  rw [collision_power pd, pow_mul] at old
  have vo := step.le
  have vs := step.size
  refine ⟨by omega,?_⟩
  rw [longer,collision_power pd, mul_comm 256,pow_mul]
  exact pd_step hn past ready step third ((pd.pow 2).pow k) old

private lemma log_ratio : log (256/255:ℝ) ≤ 39141/10000000 := by
  have h : (256/255:ℝ) ≤ (1 + (39141/10000000:ℝ)/64)^64 := by norm_num
  have z := Real.log_le_log (by norm_num) h
  rw [Real.log_pow,Nat.cast_ofNat] at z
  linarith only [z, Real.log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < 1 + (39141/10000000:ℝ)/64)]

lemma next_price (m : ℕ) :
    log ((longer m:ℝ)+65536) ≤ log ((m:ℝ)+65536) + 39141/10000000 := by
  have p : (0:ℝ) < m+65536 := by positivity
  have e : 255*((longer m:ℝ)+65536) ≤ 256*((m:ℝ)+65536) := by
    exact_mod_cast (show 255*(longer m+65536) ≤ 256*(m+65536) by unfold longer;omega)
  have h : ((longer m:ℝ)+65536)/(m+65536) ≤ 256/255 := (div_le_iff₀ p).mpr
    (by linarith only [e])
  have q := (Real.log_le_log (by positivity) h).trans log_ratio
  rw [log_div (by positivity) p.ne'] at q
  linarith only [q]

lemma climb {t : ℕ} (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) (m : ℕ) :
    ∃ q : ℕ, log ((q:ℝ)+65536) ≤ log ((m:ℝ)+65536) +
        20073/10000 * log (n:ℝ) * (log (log n) - log (log t)) ∧
      ∀ ν : Law (Perm (Fin n)), PositiveDefinite ν → Mixes (ν^m) t → Mixes (ν^q) (n/3) := by
  by_cases third : 3*t ≤ n
  · obtain ⟨v,h,step⟩ := exists_jump hn past ready
    have more := step.up
    have top : v ≤ n := by have := step.le; have := step.size; omega
    have next_ready : Ready n v := le_trans ready (log_le_log past.t_pos (Nat.cast_le.mpr more.le))
    obtain ⟨q,hq,rest⟩ := climb (t:=v) hn (past.mono more.le top) next_ready (longer m)
    refine ⟨q, ?_,fun ξ pd hξ => rest _ pd (lift_power hn past ready step third pd hξ)⟩
    have inc := (div_le_iff₀ (by have := hn.plus;positivity : (0:ℝ) < 100000*log (n:ℝ))).mp
      (show 195/(100000*log (n:ℝ)) ≤ log (log v) - log (log t) by linarith only [step.progress])
    linarith only [hq,inc,next_price m]
  refine ⟨m,?_,fun _ _ u => u.mono (by omega)⟩
  exact le_add_of_nonneg_right (mul_nonneg (by have := hn.plus;positivity)
    (sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le past.one_le_log_t) past.log_le)))
termination_by n-t
decreasing_by omega

lemma factor_count (past : PastThreshold n t) (ha : 0 < a)
    (hl : a * log (n:ℝ) ≤ log (t:ℝ)) {q : ℕ}
    (steps : log ((q:ℝ)+65536) ≤ log ((↑(1:ℕ):ℝ)+65536) +
        20073/10000 * log (n:ℝ) * (log (log n) - log (log t))) :
    (q:ℝ) ≤ 65537*(n:ℝ)^(20073/10000 * log (1/a)) := by
  have l := past.log_n_pos
  have diff : log (log n) - log (log t) ≤ log (1/a) := by
    rw [one_div, log_inv]
    have b := log_le_log (mul_pos ha l) hl
    rw [log_mul ha.ne' l.ne'] at b
    linarith only [b]
  apply le_trans (show (q:ℝ) ≤ (q:ℝ)+65536 by linarith)
  rw [← log_le_log_iff (by positivity) (by have := past.n_pos;positivity),
      log_mul (by norm_num) (rpow_pos_of_pos past.n_pos _).ne',log_rpow past.n_pos]
  rw [show (↑(1:ℕ):ℝ)+65536=65537 by norm_num] at steps
  linarith only [steps,mul_le_mul_of_nonneg_left diff l.le]

end Diameter250.Fast
end
end

section
/- Sharper/SharpPrice.lean -/
noncomputable section
open Real
namespace Diameter250.Faster.Independent.SharpClimb

def longer (m : ℕ) := 10000000 * ((m + 9999998) / 9999999)

lemma next_price (m : ℕ) :
    log ((longer m:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) + 1/9999999 := by
  have p : (0:ℝ) < m+10^14 := by positivity
  have e : 9999999*((longer m:ℝ)+10^14) ≤ 10000000*((m:ℝ)+10^14) := by
    exact_mod_cast (show 9999999*(longer m+10^14) ≤ 10000000*(m+10^14) by
      rw [show (10:ℕ)^14 = 100000000000000 by norm_num]
      unfold longer
      omega)
  have h : ((longer m:ℝ)+10^14)/(m+10^14) ≤ 10000000/9999999 :=
    (div_le_iff₀ p).mpr (by linarith only [e])
  have q := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < ((longer m:ℝ)+10^14)/(m+10^14) by positivity)
  rw [log_div (by positivity) p.ne'] at q
  linarith only [q,h]


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/SharpThin.lean -/
/-!
# The low harmonic levels for consecutive powers

On a level with 4k ≤ t the multiplicity grows by at most (1 + 8/10^8)^k.
Each nonzero eigenvalue at this level has 9999999th power at most 3^(-k).
The extra factor therefore more than pays for the new copies.
-/
noncomputable section
open Finset Equiv Real GroupDiameter Matrix UnitaryRep YoungDiagram
namespace Diameter250.Faster.Independent.SharpClimb
variable {k v t n : ℕ} {x : ℝ}

lemma copies_le (small : 4*k ≤ t) (larger : t ≤ v) (top : 100000000*v ≤ 100000006*t) :
    (3:ℝ)^k ≤ t.choose k ∧
      (v.choose k:ℝ) ≤ (100000008/100000000:ℝ)^k * t.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have eq (w : ℕ) (low : k ≤ w) : (w.choose (k+1):ℝ)*(k+1:ℝ) =
        w.choose k * ((w:ℝ)-k) := by
      have y := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq w k)
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub low] using y
    have three : 3*(k+1:ℝ) ≤ (t:ℝ)-k := by
      have l : 4*((k:ℝ)+1) ≤ t := by exact_mod_cast small
      linarith only [l,Nat.cast_nonneg (α:=ℝ) k]
    have factor : (v:ℝ)-k ≤ 100000008/100000000*((t:ℝ)-k) := by
      have u : 100000000*(v:ℝ) ≤ 100000006*t := by exact_mod_cast top
      linarith only [u,three,Nat.cast_nonneg (α:=ℝ) k]
    have p : (0:ℝ) < k+1 := by positivity
    constructor
    · apply le_of_mul_le_mul_right _ p
      rw [eq t (by omega),pow_succ,mul_assoc]
      exact mul_le_mul a three (by positivity) (by positivity)
    apply le_of_mul_le_mul_right _ p
    rw [eq v (by omega),mul_assoc,eq t (by omega),pow_succ]
    have w : (k:ℝ) ≤ v := by exact_mod_cast (show k ≤ v by omega)
    exact (mul_le_mul b factor (sub_nonneg.mpr w) (by positivity)).trans_eq (by ring)

private lemma ratio_aux {r : ℕ} {u w : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hw' : w ≤ 1) (hr : r ≠ 0)
    (price : (r:ℝ)*(u - 1) ≤ (r:ℝ)*(1 - w⁻¹) + log 3)
    (hk : 1 ≤ k) (hx : 0 ≤ x)
    (l : (3:ℝ)^k ≤ t.choose k) (b : (v.choose k:ℝ) ≤ u^k * t.choose k)
    (cost : (t.choose k:ℝ)*x^r ≤ 1) :
    (v.choose k:ℝ) * x^(r+1) ≤ w * ((t.choose k:ℝ) * x^r) := by
  have a : u^r ≤ w^r*3 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by norm_num),
      log_pow, log_pow]
    exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hu) (Nat.cast_nonneg r)).trans
      (price.trans (add_le_add
        (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hw) (Nat.cast_nonneg r)) (le_refl _)))
  have wp : 0 ≤ w^r := by positivity
  have lim : (u^k*x)^r ≤ w^r := by
    rw [mul_pow,←pow_mul,mul_comm k, pow_mul]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a k)
      (show 0 ≤ x^r by positivity)).trans
    rw [mul_pow,mul_assoc]
    have one : (w^r)^k ≤ w^r :=
      pow_le_of_le_one wp (pow_le_one₀ hw.le hw') (by omega)
    exact (mul_le_mul one ((mul_le_mul_of_nonneg_right l (by positivity)).trans cost)
      (by positivity) wp).trans_eq (mul_one _)
  have h : u^k*x ≤ w :=
    (pow_le_pow_iff_left₀ (by positivity) hw.le hr).mp lim
  rw [pow_succ x r]
  apply (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ x^r*x)).trans
  exact (by ring : u^k * t.choose k * (x^r*x) =
    (u^k*x)*(t.choose k*x^r)).le.trans
    (mul_le_mul_of_nonneg_right h (by positivity))

lemma ratio_bound (low : 4*k ≤ t) (hk : 1 ≤ k) (larger : t ≤ v)
    (top : 100000000*v ≤ 100000006*t)
    (hx : 0 ≤ x) (cost : (t.choose k:ℝ)*x^9999999 ≤ 1) :
    (v.choose k:ℝ) * x^10000000 ≤ 99999999/100000000 * ((t.choose k:ℝ) * x^9999999) := by
  obtain ⟨l,b⟩ := copies_le low larger top
  exact ratio_aux (w:=99999999/100000000) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num; linarith only [Real.log_three_gt_d9]) hk hx l b cost


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/SharpSpectral.lean -/
/-! # Summing the consecutive-power comparison over all low levels -/
noncomputable section
open Finset Equiv Real GroupDiameter Matrix UnitaryRep YoungDiagram
namespace Diameter250.Faster.Independent.SharpClimb
variable {k v t n : ℕ} {ν : Law (Perm (Fin n))}

lemma ratio_trace {M : Type} [Fintype M] [DecidableEq M]
    (V : UnitaryRep (Perm (Fin n)) M) (pd : PositiveDefinite ν)
    (low : 4*k ≤ t) (hk : 1 ≤ k) (larger : t ≤ v) (top : 100000000*v ≤ 100000006*t)
    (cost : (t.choose k:ℝ)*tr V (ν^9999999) ≤ 1) :
    (v.choose k:ℝ)*tr V (ν^10000000) ≤ 99999999/100000000*((t.choose k:ℝ)*tr V (ν^9999999)) := by
  have e (s : ℕ) : tr V (ν^s) = ∑ i, (pd V).1.eigenvalues i ^ s := by
    rw [tr,map_pow,(pd V).1.sum_eigenvalues_pow]
    rfl
  rw [e,Finset.mul_sum] at cost
  rw [e,e,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun i hi => ratio_bound low hk larger top ((pd V).eigenvalues_nonneg _)
    ((single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      ((pd V).eigenvalues_nonneg j) 9999999)) hi).trans cost)

theorem low_power (pd : PositiveDefinite ν) (ht : 2*t ≤ n) (mix : fixedTuples t (ν^9999999) ≤ 2)
    (low : 4*k ≤ t) (hk : 1 ≤ k) (larger : t ≤ v) (top : 100000000*v ≤ 100000006*t) :
    v.choose k * levelTrace k (ν^10000000) ≤
      99999999/100000000 * (t.choose k * levelTrace k (ν^9999999)) := by
  have p := pd.pow 9999999
  have cost := p.choose_mul_levelTrace_le ht mix (mem_Icc.mpr ⟨hk,by omega⟩)
  unfold levelTrace at cost ⊢
  rw [Finset.mul_sum] at cost
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro Y hy
  by_cases c : Y.tail.numTableaux = 0
  · simp [c]
  have b : (t.choose k:ℝ) * ((Y.tail.numTableaux:ℝ) * tr (specht n Y) (ν^9999999)) ≤ 1 :=
    (single_le_sum (f:=fun Z : YoungDiagram => (t.choose k:ℝ)*(Z.tail.numTableaux*tr (specht n Z) (ν^9999999)))
      (fun Z _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg Z.tail.numTableaux) (p.tr_nonneg (specht n Z)))) hy).trans cost
  have u := ratio_trace (specht n Y) pd low hk larger top
    ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (p.tr_nonneg _)
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero c))) (Nat.cast_nonneg _)).trans b)
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) Y.tail.numTableaux)]


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/SharpCycle.lean -/
noncomputable section
open Real Equiv Equiv.Perm GroupDiameter Finset
namespace Diameter250.Faster.Independent.SharpClimb
open Diameter250.Fast
variable {n t h v j ℓ k : ℕ} {ν : Law (Perm (Fin n))}

/-- Cost before shortening.  No smallness condition is put on j/t here. -/
lemma cycle_price (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2)
    (np : 0 < (n:ℝ)) (one : 1 ≤ j) (small : j ≤ h)
    (inside : t+j ≤ n) (room : 10000000*h ≤ t+j) :
    fixedTuples (t+j) (ν^10000000) ≤
      10000000 * (1+2*(4 * (n:ℝ)^2 * (h+1:ℝ)^((n:ℝ)^(2*(j:ℝ)/h:ℝ)) * (h+1:ℝ)^(2*h.sqrt))) := by
  let θ := (n:ℝ)^(2*(j:ℝ)/h:ℝ)
  have p := rpow_pos_of_pos np (2*(j:ℝ)/h)
  let e : Fin h ↪ Fin (t+j) := Fin.castLEEmb (by omega)
  let P := unif (Perm (Fin h))
  have square (c : ℕ) :
      ((n:ℝ)^(1+(c:ℝ)*j/h))^2 = (n:ℝ)^2 * θ^c := by
    simp only [θ, ← Real.rpow_natCast,← Real.rpow_mul np.le,← Real.rpow_add np]
    congr 1
    push_cast
    ring
  have moment : P.ex (fun τ => θ^τ.numCycles) ≤ (h+1:ℝ)^θ := by
    simpa only [Fintype.card_fin] using ex_pow_numCycles_le (α:=Fin h) p.le
  have cap (τ : Perm (Fin h)) : twistedTrace (ν^9999999) (viaEmbeddingHom e τ)^2 ≤
      4 * (n:ℝ)^2 * θ^τ.numCycles := by
    have u := twistedTrace_le_numCycles (pd.pow 9999999) inside one small e τ
    apply (pow_le_pow_left₀ (twistedTrace_nonneg _) (u.trans
      (mul_le_mul_of_nonneg_left mixes (by positivity))) 2).trans
    rw [mul_pow,square]
    exact le_of_eq (by ring)
  apply (Parts.compare pd e (by decide) room).trans
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add (le_refl 1)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (P.ex_mono cap).trans
  rw [Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left moment (by positivity)


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/SharpStep.lean -/
noncomputable section
open Real GroupDiameter
namespace Diameter250.Faster.Independent.SharpClimb

variable {n t v h : ℕ}

def Ready (n t : ℕ) := (8/100:ℝ) * log (n:ℝ) ≤ log (t:ℝ)

structure Jump (n t v h : ℕ) : Prop where
  up : t < v
  gap : (v:ℝ) + t / 10^18 ≤ 10000000*h
  size : 100000000*10000000*h ≤ 100000006*t
  cost : 2 * (↑(10000000*h-t) : ℝ) * log n ≤ (9999999/10000000:ℝ) * log t * h
  progress : log (log t) + 4999997 / (10^14 * log (n:ℝ)) ≤ log (log v)

lemma Jump.le (step : Jump n t v h) : v ≤ 10000000*h := by
  have r : (v:ℝ) ≤ 10000000*h := by linarith only [step.gap, Nat.cast_nonneg (α:=ℝ) t]
  exact_mod_cast r

lemma progress {L X V : ℝ} (hl : 10^12 ≤ L) (hx : 0 < X)
    (hv : X + 4999998/10^14*(X/L) ≤ V) :
    log X + 4999997/(10^14*L) ≤ log V := by
  have l : 0 < L := by linarith
  have v : 0 < V := lt_of_lt_of_le (by positivity) hv
  apply Diameter250.Fast.log_step hx v
  have sign : 0 ≤ 1 - 4999997/(10^14*L) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith only [hl]))
  apply le_trans _ (mul_le_mul_of_nonneg_left hv sign)
  field_simp
  linarith only [hl, hx, mul_le_mul_of_nonneg_right hl hx.le]


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/SharpCost.lean -/
noncomputable section
open Real GroupDiameter
namespace Diameter250.Faster.Independent.SharpClimb

variable {n t h : ℕ}

lemma room_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    10^25 * log (n:ℝ) ≤ (t:ℝ)^(1/10000000:ℝ) := by
  have l := hn.plus
  have hp := past.t_pos
  apply le_trans (b := log (n:ℝ)^2)
  · linarith only [mul_le_mul_of_nonneg_right hn.long l.le,l]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
  unfold Ready at ready
  push_cast
  linarith only [ready,hn.logs,hn.ll]

lemma ample (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    10^25 * log (n:ℝ) ≤ (t:ℝ) := by
  have x : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (le_trans (by decide) past.two_le)
  exact (room_power hn past ready).trans (by
    simpa only [Real.rpow_one] using
      (rpow_le_rpow_of_exponent_le x (by norm_num : (1:ℝ)/10000000 ≤ 1)))

lemma cost_room (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    {θ : ℝ} (small : θ ≤ 3*(t:ℝ)^(9999999/10000000:ℝ)) (hh : h+1 ≤ n) :
    120000000 * (n:ℝ)^2 * (h+1:ℝ)^θ ≤ exp (t/10^19) / t := by
  have tp := past.t_pos
  have np := hn.pos
  have l := hn.plus
  have top : θ * log (h+1:ℝ) ≤ 3*(t:ℝ)^(9999999/10000000:ℝ)*log n :=
    mul_le_mul small (log_le_log (by positivity) (by exact_mod_cast hh))
      (log_nonneg (by simp)) (by positivity)
  have lim := mul_le_mul_of_nonneg_left (room_power hn past ready)
    (by positivity : 0 ≤ (t:ℝ)^(9999999/10000000:ℝ))
  rw [← Real.rpow_add tp, show (9999999:ℝ)/10000000+1/10000000 = 1 by norm_num, Real.rpow_one] at lim
  rw [le_div_iff₀ tp,← log_le_iff_le_exp (by positivity)]
  simp only [log_mul (by positivity : (120000000:ℝ) * (n:ℝ)^2 * (h+1:ℝ)^θ ≠ 0) tp.ne',
    log_mul (by positivity : (120000000:ℝ) * (n:ℝ)^2 ≠ 0)
      (by positivity : (h+1:ℝ)^θ ≠ 0),
    log_mul (by norm_num : (120000000:ℝ) ≠ 0) (by positivity : (n:ℝ)^2 ≠ 0),
    log_pow,log_rpow (by positivity : 0 < (h+1:ℝ)),Nat.cast_ofNat]
  linarith only [lim,top,ample hn past ready,past.log_le, hn.L,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<120000000)]

lemma collapse (hn : Room n) {θ : ℝ} (p : 0 ≤ θ) :
    10000000 * (1+2*(4*(n:ℝ)^2*(h+1:ℝ)^θ*(h+1:ℝ)^(2*h.sqrt))) ≤
      120000000 * (n:ℝ)^2 * (h+1:ℝ)^(θ+↑(2*h.sqrt:ℕ):ℝ) := by
  have hi : 1 ≤ (h+1:ℝ) := by simp
  have x := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hn.one.le)
    (one_le_mul_of_one_le_of_one_le (one_le_rpow hi p) (one_le_pow₀ (n:=2*h.sqrt) hi))
  rw [Real.rpow_add (by positivity),Real.rpow_natCast]
  linarith only [x]


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/SharpAdded.lean -/
noncomputable section
open Real Equiv Equiv.Perm GroupDiameter Finset
namespace Diameter250.Faster.Independent.SharpClimb
variable {n t h v : ℕ} {ν : Law (Perm (Fin n))}

lemma added (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples (10000000*h) (ν^10000000) ≤ exp (t/10^19) / t := by
  have h1 := step.up
  have h2 := step.le
  have h3 := step.size
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have cost : (n:ℝ)^(2*(↑(10000000*h-t):ℝ)/h) ≤ (t:ℝ)^(9999999/10000000:ℝ) := by
    rw [Real.rpow_def_of_pos hn.pos,Real.rpow_def_of_pos past.t_pos,
      Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [step.cost]
  have slots : t+(10000000*h-t) = 10000000*h := by omega
  have a := cycle_price (j:=10000000*h-t) (h:=h) pd mixes hn.pos
    (by omega) (by omega) (by omega) (by omega)
  rw [slots] at a
  have b : (h.sqrt:ℝ) ≤ (t:ℝ)^(9999999/10000000:ℝ) := by
    apply le_trans _ (rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (show 1 ≤ t by have := past.two_le;omega))
      (by norm_num : (1:ℝ)/2 ≤ 9999999/10000000))
    rw [←Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' h).trans (show h ≤ t by omega)
  apply (a.trans (collapse hn (by positivity))).trans
  apply cost_room hn past ready _ (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [b,cost]


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/SharpTrace.lean -/
/-! # Shortening the auxiliary trace estimate to the next tuple level -/
noncomputable section
open Real Equiv Equiv.Perm GroupDiameter Finset
namespace Diameter250.Faster.Independent.SharpClimb
variable {n t h v : ℕ} {ν : Law (Perm (Fin n))}

lemma shortened (past : PastThreshold n t) (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples v (ν^10000000) ≤ 1+99999999/100000000 + exp (-(t/10^19)) * fixedTuples (10000000*h) (ν^10000000) := by
  have vo := step.le
  have sz := step.size
  have tv := step.up
  have each (k : ℕ) (hk : k ∈ Icc 1 n) :
      (v.choose k:ℝ) * levelTrace k (ν^10000000) ≤
        99999999/100000000 * (t.choose k * levelTrace k (ν^9999999)) +
        exp (-(t/10^19)) * ((10000000*h).choose k * levelTrace k (ν^10000000)) := by
    have before := (pd.pow 9999999).levelTrace_nonneg k
    have after := (pd.pow 10000000).levelTrace_nonneg k
    rcases le_total (4*k) t with low|high
    · exact le_add_of_le_of_nonneg
        (low_power pd (by omega) mixes low (mem_Icc.mp hk).1 tv.le (by omega)) (by positivity)
    have bound := Diameter250.Fast.shrink (ℓ:=10000000*h) (by have := past.two_le;omega) high (by omega)
      (by push_cast;exact step.gap : (v:ℝ)+t/10^18 ≤ ↑(10000000*h))
    exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right bound after).trans (mul_assoc ..).le)
  have total := Finset.sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← mul_sum] at total
  rw [fixedTuples_eq_sum_levels (by omega)] at mixes ⊢
  rw [fixedTuples_eq_sum_levels (by omega)]
  linarith only [total,mul_le_mul_of_nonneg_left mixes (by positivity : (0:ℝ) ≤ 99999999/100000000),
    Real.exp_pos (-(t/10^19:ℝ))]

lemma pd_step (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples v (ν^10000000) ≤ 2 := by
  have tp := past.t_pos
  apply (shortened past step third pd mixes).trans
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (added hn past ready step third pd mixes) (Real.exp_pos _).le)).trans
  rw [Real.exp_neg]
  have many : (100000000:ℝ) ≤ t := by
    linarith only [ample hn past ready, hn.L]
  field_simp
  linarith only [many]


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/SharpJump.lean -/
noncomputable section
open Real GroupDiameter
namespace Diameter250.Faster.Independent.SharpClimb

variable {n t : ℕ}

/-- Round the next tuple level and the auxiliary block size while preserving the gain. -/
theorem exists_jump (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    ∃ v h, Jump n t v h := by
  let x := log (t:ℝ)/log (n:ℝ)
  have l := hn.plus
  have tp := past.t_pos
  have xlo : 8/100 ≤ x := by
    apply (le_div_iff₀ l).mpr
    unfold Ready at ready
    linarith only [ready]
  have xhi : x ≤ 1 := (div_le_one l).mpr past.log_le
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) xlo
  have r0 : Diameter250.Fast.Ready n t := by
    unfold Diameter250.Fast.Ready
    unfold Ready at ready
    linarith only [ready, l]
  have many : (10:ℝ)^50 ≤ t := by
    linarith only [Diameter250.Fast.ample hn past r0, hn.long]
  let b := 4999998/10^14*x
  have bp : 0 < b := by unfold b; positivity
  have good : 0 < 1-b := by unfold b; linarith only [xhi]
  let v : ℕ := ⌈t/(1-b)⌉₊
  have vlo : (t:ℝ) ≤ (1-b)*v := (div_le_iff₀' good).mp (Nat.le_ceil _)
  have vp : 0 < (v:ℝ) := pos_of_mul_pos_right (tp.trans_le vlo) good.le
  have vhi : (v:ℝ) - t ≤ 4999998/10^14*x*v + 1 := by
    have c := Nat.ceil_lt_add_one (show 0 ≤ t/(1-b) by positivity)
    change (v:ℝ) < _ at c
    have d := mul_lt_mul_of_pos_right c good
    rw [add_mul,div_mul_cancel₀ _ good.ne'] at d
    change (v:ℝ)-t ≤ b*v+1
    linarith only [d,bp]
  have tv : t < v := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [vlo,mul_pos bp vp]
  let h : ℕ := ⌈((v:ℝ)+t/10^18)/10000000⌉₊
  have gap : (v:ℝ) + t/10^18 ≤ 10000000*h :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 10000000)).mp (Nat.le_ceil _)
  have hi : 10000000*(h:ℝ) ≤ (v:ℝ)+t/10^18+10000000 := by
    have c : (h:ℝ) < ((v:ℝ)+t/10^18)/10000000+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [c]
  have v2 : (v:ℝ) ≤ 10000000*h := by linarith only [gap,tp]
  have th : (t:ℝ) ≤ 10000000*h := (Nat.cast_le.mpr tv.le).trans v2
  have step : 10000000*(h:ℝ)-t ≤ 4999999/10^14 * x * (10000000*h) := by
    linarith only [hi,vhi,mul_le_mul_of_nonneg_left v2 xp.le,
      mul_le_mul_of_nonneg_right xlo (show (0:ℝ) ≤ 10000000*h by positivity), th, many]
  have size : 100000000*10000000*h ≤ 100000006*t := by
    have z := mul_le_mul_of_nonneg_right xhi (Nat.cast_nonneg (α:=ℝ) h)
    have u : 100000000*10000000*(h:ℝ) ≤ 100000006*t := by linarith only [z,step,Nat.cast_nonneg (α:=ℝ) h]
    exact_mod_cast u
  refine ⟨v,h,tv,gap,size,?_,?_⟩
  · have nat : t ≤ 10000000*h := by exact_mod_cast th
    rw [Nat.cast_sub nat,Nat.cast_mul,Nat.cast_ofNat]
    have e : x*log (n:ℝ) = log (t:ℝ) := div_mul_cancel₀ _ l.ne'
    have a := mul_le_mul_of_nonneg_right step l.le
    rw [← e]
    linarith only [a,mul_nonneg (mul_nonneg xp.le l.le) (Nat.cast_nonneg (α:=ℝ) h)]
  exact progress (by linarith only [hn.long]) (zero_lt_one.trans_le past.one_le_log_t)
    (Diameter250.Fast.log_step tp vp vlo)


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/SharpClimb.lean -/
/-!
The consecutive-power argument with powers 9,999,999 and 10,000,000.
The additive term in the potential absorbs rounding at every step.
-/
noncomputable section
open Real Equiv GroupDiameter
namespace Diameter250.Faster.Independent.SharpClimb
variable {n t v h m : ℕ} {ν : Law (Perm (Fin n))}

lemma lift_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n) (pd : PositiveDefinite ν)
    (mix : Mixes (ν^m) t) : Mixes (ν^(longer m)) v := by
  let k := (m+9999998)/9999999
  have before : Mixes (ν^(k*9999999)) t := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k*9999999 by unfold k;omega)
    rw [hj,pow_add]
    exact mix.mul_right _
  have old := before.collisions_le
  rw [Diameter250.Fast.collision_power pd, pow_mul] at old
  have vo := step.le
  have vs := step.size
  refine ⟨by omega,?_⟩
  rw [longer,Diameter250.Fast.collision_power pd, mul_comm 10000000,pow_mul]
  exact pd_step hn past ready step third ((pd.pow 2).pow k) old

theorem climb {t : ℕ} (hn : Room n) (past : PastThreshold n t)
    (ready : (8/100:ℝ) * log (n:ℝ) ≤ log (t:ℝ)) (m : ℕ) :
    ∃ q : ℕ, log ((q:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) +
        2000002/1000000 * log (n:ℝ) * (log (log n) - log (log t)) ∧
      ∀ ν : Law (Perm (Fin n)), PositiveDefinite ν → Mixes (ν^m) t → Mixes (ν^q) (n/3) := by
  by_cases third : 3*t ≤ n
  · obtain ⟨v,h,step⟩ := exists_jump hn past ready
    have more := step.up
    have top : v ≤ n := by have := step.le; have := step.size; omega
    have next_ready : Ready n v := le_trans ready (log_le_log past.t_pos (Nat.cast_le.mpr more.le))
    obtain ⟨q,hq,rest⟩ := climb (t:=v) hn (past.mono more.le top) next_ready (longer m)
    refine ⟨q, ?_,fun ξ pd hξ => rest _ pd (lift_power hn past ready step third pd hξ)⟩
    have inc := (div_le_iff₀ (by have := hn.plus;positivity : (0:ℝ) < 10^14*log (n:ℝ))).mp
      (show 4999997/(10^14*log (n:ℝ)) ≤ log (log v) - log (log t) by linarith only [step.progress])
    linarith only [hq,inc,next_price m]
  refine ⟨m,?_,fun _ _ u => u.mono (by omega)⟩
  exact le_add_of_nonneg_right (mul_nonneg (by have := hn.plus;positivity)
    (sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le past.one_le_log_t) past.log_le)))
termination_by n-t
decreasing_by omega


end Diameter250.Faster.Independent.SharpClimb
end
end

section
/- Sharper/LowClimb.lean -/
/-! Use the same consecutive powers starting at t ≥ n^.001.
Only the lower endpoint in the rounding and error estimates changes. -/
noncomputable section
open Real Equiv Equiv.Perm GroupDiameter Finset
namespace Diameter250.Faster.Independent.LowClimb
open SharpClimb

variable {n t v h m : ℕ} {ν : Law (Perm (Fin n))}

def Ready (n t : ℕ) := (1/1000:ℝ) * log (n:ℝ) ≤ log (t:ℝ)

lemma room_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    10^25 * log (n:ℝ) ≤ (t:ℝ)^(1/10000000:ℝ) := by
  have l := hn.plus
  have hp := past.t_pos
  apply le_trans (b := log (n:ℝ)^2)
  · linarith only [mul_le_mul_of_nonneg_right hn.long l.le,l]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
  unfold Ready at ready
  push_cast
  linarith only [ready,hn.logs,hn.ll]

lemma ample (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    10^25 * log (n:ℝ) ≤ (t:ℝ) := by
  have x : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (le_trans (by decide) past.two_le)
  exact (room_power hn past ready).trans (by
    simpa only [Real.rpow_one] using
      (rpow_le_rpow_of_exponent_le x (by norm_num : (1:ℝ)/10000000 ≤ 1)))

lemma cost_room (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    {θ : ℝ} (small : θ ≤ 3*(t:ℝ)^(9999999/10000000:ℝ)) (hh : h+1 ≤ n) :
    120000000 * (n:ℝ)^2 * (h+1:ℝ)^θ ≤ exp (t/10^19) / t := by
  have tp := past.t_pos
  have np := hn.pos
  have l := hn.plus
  have top : θ * log (h+1:ℝ) ≤ 3*(t:ℝ)^(9999999/10000000:ℝ)*log n :=
    mul_le_mul small (log_le_log (by positivity) (by exact_mod_cast hh))
      (log_nonneg (by simp)) (by positivity)
  have lim := mul_le_mul_of_nonneg_left (room_power hn past ready)
    (by positivity : 0 ≤ (t:ℝ)^(9999999/10000000:ℝ))
  rw [← Real.rpow_add tp, show (9999999:ℝ)/10000000+1/10000000 = 1 by norm_num, Real.rpow_one] at lim
  rw [le_div_iff₀ tp,← log_le_iff_le_exp (by positivity)]
  simp only [log_mul (by positivity : (120000000:ℝ) * (n:ℝ)^2 * (h+1:ℝ)^θ ≠ 0) tp.ne',
    log_mul (by positivity : (120000000:ℝ) * (n:ℝ)^2 ≠ 0)
      (by positivity : (h+1:ℝ)^θ ≠ 0),
    log_mul (by norm_num : (120000000:ℝ) ≠ 0) (by positivity : (n:ℝ)^2 ≠ 0),
    log_pow,log_rpow (by positivity : 0 < (h+1:ℝ)),Nat.cast_ofNat]
  linarith only [lim,top,ample hn past ready,past.log_le, hn.L,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<120000000)]

theorem exists_jump (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    ∃ v h, Jump n t v h := by
  let x := log (t:ℝ)/log (n:ℝ)
  have l := hn.plus
  have tp := past.t_pos
  have xlo : 1/1000 ≤ x := by
    apply (le_div_iff₀ l).mpr
    unfold Ready at ready
    linarith only [ready]
  have xhi : x ≤ 1 := (div_le_one l).mpr past.log_le
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) xlo
  have r0 : Diameter250.Fast.Ready n t := by
    unfold Diameter250.Fast.Ready
    unfold Ready at ready
    linarith only [ready, l]
  have many : (10:ℝ)^50 ≤ t := by
    linarith only [Diameter250.Fast.ample hn past r0, hn.long]
  let b := 4999998/10^14*x
  have bp : 0 < b := by unfold b; positivity
  have good : 0 < 1-b := by unfold b; linarith only [xhi]
  let v : ℕ := ⌈t/(1-b)⌉₊
  have vlo : (t:ℝ) ≤ (1-b)*v := (div_le_iff₀' good).mp (Nat.le_ceil _)
  have vp : 0 < (v:ℝ) := pos_of_mul_pos_right (tp.trans_le vlo) good.le
  have vhi : (v:ℝ) - t ≤ 4999998/10^14*x*v + 1 := by
    have c := Nat.ceil_lt_add_one (show 0 ≤ t/(1-b) by positivity)
    change (v:ℝ) < _ at c
    have d := mul_lt_mul_of_pos_right c good
    rw [add_mul,div_mul_cancel₀ _ good.ne'] at d
    change (v:ℝ)-t ≤ b*v+1
    linarith only [d,bp]
  have tv : t < v := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [vlo,mul_pos bp vp]
  let h : ℕ := ⌈((v:ℝ)+t/10^18)/10000000⌉₊
  have gap : (v:ℝ) + t/10^18 ≤ 10000000*h :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 10000000)).mp (Nat.le_ceil _)
  have hi : 10000000*(h:ℝ) ≤ (v:ℝ)+t/10^18+10000000 := by
    have c : (h:ℝ) < ((v:ℝ)+t/10^18)/10000000+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [c]
  have v2 : (v:ℝ) ≤ 10000000*h := by linarith only [gap,tp]
  have th : (t:ℝ) ≤ 10000000*h := (Nat.cast_le.mpr tv.le).trans v2
  have step : 10000000*(h:ℝ)-t ≤ 4999999/10^14 * x * (10000000*h) := by
    linarith only [hi,vhi,mul_le_mul_of_nonneg_left v2 xp.le,
      mul_le_mul_of_nonneg_right xlo (show (0:ℝ) ≤ 10000000*h by positivity), th, many]
  have size : 100000000*10000000*h ≤ 100000006*t := by
    have z := mul_le_mul_of_nonneg_right xhi (Nat.cast_nonneg (α:=ℝ) h)
    have u : 100000000*10000000*(h:ℝ) ≤ 100000006*t := by linarith only [z,step,Nat.cast_nonneg (α:=ℝ) h]
    exact_mod_cast u
  refine ⟨v,h,tv,gap,size,?_,?_⟩
  · have nat : t ≤ 10000000*h := by exact_mod_cast th
    rw [Nat.cast_sub nat,Nat.cast_mul,Nat.cast_ofNat]
    have e : x*log (n:ℝ) = log (t:ℝ) := div_mul_cancel₀ _ l.ne'
    have a := mul_le_mul_of_nonneg_right step l.le
    rw [← e]
    linarith only [a,mul_nonneg (mul_nonneg xp.le l.le) (Nat.cast_nonneg (α:=ℝ) h)]
  exact progress (by linarith only [hn.long]) (zero_lt_one.trans_le past.one_le_log_t)
    (Diameter250.Fast.log_step tp vp vlo)

lemma added (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples (10000000*h) (ν^10000000) ≤ exp (t/10^19) / t := by
  have h1 := step.up
  have h2 := step.le
  have h3 := step.size
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have cost : (n:ℝ)^(2*(↑(10000000*h-t):ℝ)/h) ≤ (t:ℝ)^(9999999/10000000:ℝ) := by
    rw [Real.rpow_def_of_pos hn.pos,Real.rpow_def_of_pos past.t_pos,
      Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [step.cost]
  have slots : t+(10000000*h-t) = 10000000*h := by omega
  have a := cycle_price (j:=10000000*h-t) (h:=h) pd mixes hn.pos
    (by omega) (by omega) (by omega) (by omega)
  rw [slots] at a
  have b : (h.sqrt:ℝ) ≤ (t:ℝ)^(9999999/10000000:ℝ) := by
    apply le_trans _ (rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (show 1 ≤ t by have := past.two_le;omega))
      (by norm_num : (1:ℝ)/2 ≤ 9999999/10000000))
    rw [←Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' h).trans (show h ≤ t by omega)
  apply (a.trans (collapse hn (by positivity))).trans
  apply cost_room hn past ready _ (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [b,cost]

lemma pd_step (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples v (ν^10000000) ≤ 2 := by
  have tp := past.t_pos
  apply (shortened past step third pd mixes).trans
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (added hn past ready step third pd mixes) (Real.exp_pos _).le)).trans
  rw [Real.exp_neg]
  have many : (100000000:ℝ) ≤ t := by
    linarith only [ample hn past ready, hn.L]
  field_simp
  linarith only [many]

lemma lift_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n) (pd : PositiveDefinite ν)
    (mix : Mixes (ν^m) t) : Mixes (ν^(longer m)) v := by
  let k := (m+9999998)/9999999
  have before : Mixes (ν^(k*9999999)) t := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k*9999999 by unfold k;omega)
    rw [hj,pow_add]
    exact mix.mul_right _
  have old := before.collisions_le
  rw [Diameter250.Fast.collision_power pd, pow_mul] at old
  have vo := step.le
  have vs := step.size
  refine ⟨by omega,?_⟩
  rw [longer,Diameter250.Fast.collision_power pd, mul_comm 10000000,pow_mul]
  exact pd_step hn past ready step third ((pd.pow 2).pow k) old

theorem climb {t : ℕ} (hn : Room n) (past : PastThreshold n t)
    (ready : (1/1000:ℝ) * log (n:ℝ) ≤ log (t:ℝ)) (m : ℕ) :
    ∃ q : ℕ, log ((q:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) +
        2000002/1000000 * log (n:ℝ) * (log (log n) - log (log t)) ∧
      ∀ ν : Law (Perm (Fin n)), PositiveDefinite ν → Mixes (ν^m) t → Mixes (ν^q) (n/3) := by
  by_cases third : 3*t ≤ n
  · obtain ⟨v,h,step⟩ := exists_jump hn past ready
    have more := step.up
    have top : v ≤ n := by have := step.le; have := step.size; omega
    have next_ready : Ready n v := le_trans ready (log_le_log past.t_pos (Nat.cast_le.mpr more.le))
    obtain ⟨q,hq,rest⟩ := climb (t:=v) hn (past.mono more.le top) next_ready (longer m)
    refine ⟨q, ?_,fun ξ pd hξ => rest _ pd (lift_power hn past ready step third pd hξ)⟩
    have inc := (div_le_iff₀ (by have := hn.plus;positivity : (0:ℝ) < 10^14*log (n:ℝ))).mp
      (show 4999997/(10^14*log (n:ℝ)) ≤ log (log v) - log (log t) by linarith only [step.progress])
    linarith only [hq,inc,next_price m]
  refine ⟨m,?_,fun _ _ u => u.mono (by omega)⟩
  exact le_add_of_nonneg_right (mul_nonneg (by have := hn.plus;positivity)
    (sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le past.one_le_log_t) past.log_le)))
termination_by n-t
decreasing_by omega


end Diameter250.Faster.Independent.LowClimb
end
end

section
/- Six/ExitMixing.lean -/
/-! Tuples to the identity return bound in the two walk tests of §17. -/
noncomputable section
open Real Diameter250 Diameter250.Faster.Independent GroupDiameter Equiv Filter
namespace Six.PowerPrice

structure Test {n : ℕ} (ν : Law (Perm (Fin n))) (x a : ℝ) : Prop where
  pd : PositiveDefinite ν
  low : 0.014 ≤ x
  high : x ≤ 0.24
  nonneg : 0 ≤ a
  initial : ∃ t m : ℕ, PastThreshold n t ∧
    (x - 0.0000000002) * log (n:ℝ) ≤ log (t:ℝ) ∧
    (m:ℝ) ≤ (n:ℝ)^(a + 0.0001) ∧ Mixes (ν^m) t

def Returns (n : ℕ) : Prop :=
  ∀ {ν : Law (Perm (Fin n))} {x a : ℝ}, Test ν x a →
    ∃ M : ℕ, 0 < M ∧ (n:ℝ) * log (n:ℝ) ≤ M ∧
      6 * (M:ℝ) ≤ (n:ℝ)^(a + price x + 0.0003) ∧
      (n.factorial:ℝ) * (ν^M).mass 1 ≤ 3

lemma identity_mass {n : ℕ} {ν : Law (Perm (Fin n))} {ε : ℝ}
    (h : UniformUpToSign ε ν) (he : ε ≤ 1) :
    (n.factorial:ℝ) * ν.mass 1 ≤ 3 := by
  have h1 := (le_abs_self _).trans ((h 1).trans he)
  have bias : |ν.ex sgn * sgn (1 : Perm (Fin n))| ≤ 1 := by
    rw [abs_mul, abs_sgn, mul_one]
    exact ν.abs_ex_le_const fun g => (abs_sgn g).le
  linarith only [h1,(le_abs_self _).trans bias]

theorem returns : ∀ᶠ n : ℕ in atTop, Returns n := by
  obtain ⟨r, hr, C, whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,
    absorb (6 * (r:ℝ) * (2 + 10^14)) (by norm_num : (0:ℝ) < 0.0001),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with n hn small big
  intro ν x a test
  obtain ⟨t,m,past,hl,hm,mix⟩ := test.initial
  have ready : (1/1000:ℝ) * log (n:ℝ) ≤ log (t:ℝ) := by
    apply le_trans _ hl
    exact mul_le_mul_of_nonneg_right (by linarith only [test.low]) hn.plus.le
  obtain ⟨q,hq,step⟩ := LowClimb.climb hn past ready m
  have cost := power hn test.low test.high test.nonneg hm hl small hq
  have mix' : Mixes (ν^(q + pad n)) (n/3) := by
    rw [pow_add]
    exact (step _ test.pd mix).mul_right _
  have u := whole n (by have := hn.size; omega) (List.replicate r (ν^(q + pad n)))
    (by intro ξ hξ; rw [(List.mem_replicate.mp hξ).2]; exact mix') (by simp)
  rw [List.prod_replicate, ← pow_mul] at u
  have floor : (n:ℝ) * log (n:ℝ) ≤ (↑((q + pad n)*r):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_add_left _ q).trans
      (Nat.le_mul_of_pos_right _ hr)))
  exact ⟨_, Nat.cast_pos.mp ((mul_pos hn.pos hn.plus).trans_le floor), floor,
    cost, identity_mass u ((div_le_one hn.pos).mpr big)⟩

end Six.PowerPrice
end
end

section
/- Faster/RealBound.lean -/
/-! A uniform bound on diameter and word length for a positive real exponent. -/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN Vtlean.FiniteSimple
namespace Diameter250.Faster

def RealBound (a : ℝ) : Prop :=
  ∃ C₀ : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
    ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (C₀:ℝ) * (n:ℝ)^a ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ (w.length : ℝ) ≤ (C₀:ℝ) * (n:ℝ)^a ∧ w.prod = g

theorem uniform_real {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ → diam S ≤ (n:ℝ)^a) : RealBound a := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let C₀ := (N+1)^(N+1)
  have hc : 1 ≤ C₀ := Nat.one_le_pow _ _ (by omega)
  refine ⟨C₀,?_⟩
  intro n S gen
  have radius : 0 ≤ (C₀:ℝ) * (n:ℝ)^a :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rcases subsingleton_or_nontrivial (A n) with trivialG | nt
  · refine ⟨?_,?_⟩
    · rw [SimpleGraph.diam_eq_zero.mpr (.inr trivialG),Nat.cast_zero]
      exact radius
    intro g
    exact ⟨[],by simp,by simpa only [List.length_nil,Nat.cast_zero] using radius,
      Subsingleton.elim _ _⟩
  have np : 0 < n := by
    by_contra! bad
    have : n = 0 := by omega
    subst n
    exact not_nontrivial (A 0) nt
  have hS : Subgroup.closure (S.toFinset : Set (A n)) = ⊤ := by
    simpa only [Set.coe_toFinset] using gen
  have d : diam S.toFinset ≤ (C₀:ℝ) * (n:ℝ)^a := by
    rcases le_or_gt N n with large | small
    · exact (hN n large hS).trans
        (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hc))
    have low : n^n ≤ C₀ :=
      (Nat.pow_le_pow_left (by omega : n ≤ N+1) n).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have low' : (n:ℝ)^n ≤ (C₀:ℝ) := by exact_mod_cast low
    exact (crude hS).trans (low'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow (Nat.one_le_cast.mpr np) ha.le)))
  refine ⟨?_,?_⟩
  · unfold diam at d
    simpa only [Set.coe_toFinset] using d
  intro g
  have m := (diam_le_iff hS radius).mp d g
  obtain ⟨w,p,l,r⟩ := (mem_ball_iff radius).mp m
  exact ⟨w,by simpa only [Set.mem_toFinset] using p,l,r⟩

end Diameter250.Faster
end
end

section
/- Six/AltReturn.lean -/
/-! Passing between the regular walk on the alternating group and the
tuple law on all permutations. No loss of a factor of two at the identity. -/
noncomputable section
open Real Equiv GroupDiameter Babai.Alt
namespace Six.OnAlt
open PowerPrice TraceRegular
variable {n : ℕ}

def extend (μ : Law (A n)) : Law (Perm (Fin n)) := μ.map Subtype.val

theorem extend_pow (μ : Law (A n)) (k : ℕ) : extend μ ^ k = extend (μ ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, pow_succ, ih]; rfl

theorem return_eq (μ : Law (A n)) (M : ℕ) :
    (K μ.mass ^ M) 1 1 = (extend μ ^ M).mass 1 := by
  rw [extend_pow]
  have h : (extend (μ^M)).mass 1 = (μ^M).mass 1 :=
    Law.mass_map_of_injective (μ^M) Subtype.val_injective (1 : A n)
  rw [h]
  refine pow_apply_one _ (fun k g => (μ^k).mass g) ?_ ?_ M 1
  · intro x
    rw [pow_zero]
    change (Law.pure (1 : A n)).mass x = _
    rw [Law.mass_pure]
    split_ifs <;> first | rfl | grind
  · intro j x
    rw [pow_succ']
    change (μ.bind (fun y => (μ ^ j).map fun g => y * g)).mass x = _
    rw [Law.mass_bind, μ.ex_eq_sum_mass]
    refine Finset.sum_congr rfl fun y _ => congrArg (μ.mass y * ·) ?_
    rw [Law.mass_map, Law.mass]
    simp only [eq_inv_mul_iff_mul_eq]

lemma twice (hn : 2 ≤ n) :
    2 * (Fintype.card (A n) : ℝ) = n.factorial := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have h := two_mul_card_alternatingGroup (α := Fin n)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  exact_mod_cast h

theorem small_return (hn : 2 ≤ n) (hr : Returns n)
    {μ : Law (A n)} {x a : ℝ} (test : Test (extend μ) x a) :
    ∃ M : ℕ, 0 < M ∧ (n:ℝ) * log (n:ℝ) ≤ M ∧
      6 * (M:ℝ) ≤ (n:ℝ)^(a + price x + 0.0003) ∧
      (Fintype.card (A n) : ℝ) * (K μ.mass ^ M) 1 1 ≤ 3/2 := by
  obtain ⟨M, pos, big, up, ret⟩ := hr test
  refine ⟨M,pos,big,up,?_⟩
  rw [return_eq]
  rw [← twice hn] at ret
  linarith only [ret]

end Six.OnAlt
end
end

section
/- Six/TraceCutoff.lean -/
/-! The radius of the Chebyshev truncation at the parameters of
paper.tex lines 2086 and 3228, including both ceiling operations. -/

namespace Six.TraceCutoff

open Six.TraceChebyshev Filter

/-- A sufficient finite bound on the logarithm for the final parameters. -/
theorem cutoff_lt {x : ℝ} (hx : 2 ≤ x) (hl : Real.log x ≤ 1 / 72 * x ^ (0.001 : ℝ)) :
    (cutoff ⌈x ^ (8.187 : ℝ)⌉₊ (x * Real.log x) : ℝ) * x ^ (1.626 : ℝ) <
      x ^ (6.22 : ℝ) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_nonneg hx1
  let N := ⌈x ^ (8.187 : ℝ)⌉₊
  have hN : (N : ℝ) ≤ 2 * x ^ (8.187 : ℝ) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ x ^ (8.187 : ℝ))
    have h1 := Real.self_le_rpow_of_one_le hx1 (by norm_num : (1 : ℝ) ≤ 8.187)
    unfold N
    linarith
  have hsq : (x ^ (4.594 : ℝ)) ^ 2 = x ^ (8.187 : ℝ) * x * x ^ (0.001 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add_one hx0.ne', ← Real.rpow_add hx0]
    norm_num
  have hbase : (N : ℝ) * (x * Real.log x) ≤ (x ^ (4.594 : ℝ) / 6) ^ 2 := by
    calc
      _ ≤ 2 * x ^ (8.187 : ℝ) * (x * (1 / 72 * x ^ (0.001 : ℝ))) :=
        mul_le_mul hN (mul_le_mul_of_nonneg_left hl hx0.le) (by positivity) (by positivity)
      _ = _ := by rw [div_pow, hsq]; ring
  have hs := Real.sqrt_le_iff.mpr ⟨by positivity, hbase⟩
  have hc : (cutoff N (x * Real.log x) : ℝ) < x ^ (4.594 : ℝ) := by
    unfold cutoff
    have h2 := Real.self_le_rpow_of_one_le hx1 (by norm_num : (1 : ℝ) ≤ 4.594)
    have hceil := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 3 * Real.sqrt ((N : ℝ) * (x * Real.log x)))
    linarith
  calc
    _ < x ^ (4.594 : ℝ) * x ^ (1.626 : ℝ) := mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num

/-- The loss from the two ceilings and the logarithm is absorbed by
the difference between 6.2195 and 6.22. -/
theorem eventually_cutoff : ∀ᶠ n : ℕ in atTop,
    (cutoff ⌈(n : ℝ) ^ (8.187 : ℝ)⌉₊ ((n : ℝ) * Real.log n) : ℝ) *
      (n : ℝ) ^ (1.626 : ℝ) < (n : ℝ) ^ (6.22 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).bound
    (by norm_num : (0 : ℝ) < 1 / 72)
  have hsmall : ∀ᶠ x : ℝ in atTop,
      (cutoff ⌈x ^ (8.187 : ℝ)⌉₊ (x * Real.log x) : ℝ) * x ^ (1.626 : ℝ) <
        x ^ (6.22 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), h] with x hx hl
    apply cutoff_lt hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ x ^ (0.001 : ℝ))] at hl
    exact (le_abs_self _).trans hl
  exact tendsto_natCast_atTop_atTop.eventually hsmall

end Six.TraceCutoff
end

section
/- Six/TracePair.lean -/
/-!
# Short differences

Lines 1464–1472 of paper.tex use the same sum of squares twice. The estimate
for ordered pairs includes the diagonal, as required for the fibre bound.
-/

namespace Six.TracePair

open Finset

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable (x : ι → E)

theorem mean_sq_identity :
    ∑ i, ∑ j, ‖x i - x j‖ ^ 2 =
      2 * (Fintype.card ι : ℝ) * (∑ i, ‖x i‖ ^ 2) - 2 * ‖∑ i, x i‖ ^ 2 := by
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  ring

theorem mean_sq_le :
    ∑ i, ∑ j, ‖x i - x j‖ ^ 2 ≤ 2 * (Fintype.card ι : ℝ) * ∑ i, ‖x i‖ ^ 2 := by
  rw [mean_sq_identity]
  exact sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))

theorem sum_sq_le {s : ℝ} (hx : ∀ i, ‖x i‖ ≤ s) :
    ∑ i, ∑ j, ‖x i - x j‖ ^ 2 ≤ 2 * (Fintype.card ι : ℝ) ^ 2 * s ^ 2 := by
  calc
    _ ≤ _ := mean_sq_le x
    _ ≤ 2 * (Fintype.card ι : ℝ) * ∑ _i : ι, s ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- At least the stated fraction of ordered pairs have short difference. -/
theorem many_pairs {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hx : ∀ i, ‖x i‖ ≤ s) :
    (1 - 2 / a ^ 2) * (Fintype.card ι : ℝ) ^ 2 ≤
      ((univ.filter fun p : ι × ι => ‖x p.1 - x p.2‖ ≤ a * s).card : ℝ) := by
  have hden : 0 < (a * s) ^ 2 := by positivity
  rw [← sum_boole]
  calc
    _ = (Fintype.card ι : ℝ) ^ 2 - (2 * (Fintype.card ι : ℝ) ^ 2 * s ^ 2) / (a * s) ^ 2 :=
      by field_simp
    _ ≤ (Fintype.card ι : ℝ) ^ 2 - (∑ i, ∑ j, ‖x i - x j‖ ^ 2) / (a * s) ^ 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_right (sum_sq_le x hx) hden.le) _
    _ = ∑ p : ι × ι, (1 - ‖x p.1 - x p.2‖ ^ 2 / (a * s) ^ 2) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
        mul_one, ← sum_div, Fintype.sum_prod_type, pow_two]
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      split
      · exact sub_le_self _ (div_nonneg (sq_nonneg _) hden.le)
      · rename_i hp
        exact sub_nonpos.mpr ((one_le_div hden).mpr
          (pow_le_pow_left₀ (by positivity) (not_le.mp hp).le _))

/-- Fixing one member of the fibre still gives many distinct differences. -/
theorem many_from_one [Nonempty ι] {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hx : ∀ i, ‖x i‖ ≤ s) :
    ∃ i : ι, (1 - 2 / a ^ 2) * (Fintype.card ι : ℝ) ≤
      ((univ.filter fun j : ι => ‖x i - x j‖ ≤ a * s).card : ℝ) := by
  have h : (∑ _i : ι, (1 - 2 / a ^ 2) * (Fintype.card ι : ℝ)) ≤
      ∑ i : ι, ((univ.filter fun j : ι => ‖x i - x j‖ ≤ a * s).card : ℝ) := by
    have h' := many_pairs x ha hs hx
    rw [← sum_boole, Fintype.sum_prod_type] at h'
    simp only [sum_boole] at h'
    rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, ← pow_two]
    exact h'
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨i, hi⟩

end Six.TracePair
end

section
/- Six/TraceShort.lean -/
/-!
# A short conjugate

Paper.tex, lines 1462–1470. The ordered pairs in the sum of squared distances
include the diagonal. Removing it gives an estimate for a nonzero power.
-/

noncomputable section
namespace Six.TraceShort

open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem distinct_pair {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → E)
    {s : ℝ} (hx : ∀ i, ‖x i‖ ≤ s) :
    ∃ i j, i < j ∧ (n : ℝ) * ‖x j - x i‖ ^ 2 ≤ 2 * ((n : ℝ) + 1) * s ^ 2 := by
  by_contra! bad
  have row (i : Fin (n+1)) :
      2 * ((n : ℝ) + 1) * s ^ 2 < ∑ j, ‖x i - x j‖ ^ 2 := by
    have hc : (univ.erase i).card = n := by simp
    have hne : (univ.erase i).Nonempty := card_pos.mp (hc.symm ▸ hn)
    have h : (∑ _j ∈ univ.erase i, 2 * ((n : ℝ) + 1) * s ^ 2) <
        ∑ j ∈ univ.erase i, (n : ℝ) * ‖x i - x j‖ ^ 2 := by
      refine sum_lt_sum_of_nonempty hne fun j hj => ?_
      rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with hj' | hj'
      · exact bad j i hj'
      · rw [norm_sub_rev]
        exact bad i j hj'
    rw [sum_const, hc, nsmul_eq_mul, ← mul_sum] at h
    rw [← add_sum_erase _ _ (mem_univ i)]
    simpa using (mul_lt_mul_iff_right₀ (show 0 < (n : ℝ) by positivity)).mp h
  have h : (∑ _i : Fin (n+1), 2 * ((n : ℝ) + 1) * s ^ 2) <
      ∑ i, ∑ j, ‖x i - x j‖ ^ 2 :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => row i
  have hs := h.trans_le (TracePair.sum_sq_le x hx)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hs
  linarith

/-- Pass from two iterates to their positive difference. -/
theorem short_power_sq (A : E →ₗᵢ[ℝ] E) (v : E) {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧
      (n : ℝ) * ‖(A ^ j) v - v‖ ^ 2 ≤ 2 * ((n : ℝ) + 1) * ‖v‖ ^ 2 := by
  obtain ⟨i, j, hij, h⟩ := distinct_pair hn (fun i => (A ^ i.val) v)
    (s := ‖v‖) (fun i => (A ^ i.val).norm_map v |>.le)
  refine ⟨j.val - i.val, by omega, by omega, ?_⟩
  have hdist : ‖(A ^ j.val) v - (A ^ i.val) v‖ = ‖(A ^ (j.val - i.val)) v - v‖ := by
    rw [← (A ^ i.val).norm_map ((A ^ (j.val - i.val)) v - v), map_sub]
    change _ = ‖(A ^ i.val * A ^ (j.val - i.val)) v - (A ^ i.val) v‖
    rw [← pow_add, Nat.add_sub_of_le (show i.val ≤ j.val from hij.le)]
  rw [← hdist]
  exact h

theorem short_power (A : E →ₗᵢ[ℝ] E) (v : E) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 10000 ∧ ‖(A ^ j) v - v‖ ≤ 1.415 * ‖v‖ := by
  obtain ⟨j, hj, hj', h⟩ := short_power_sq A v (n := 10000) (by norm_num)
  refine ⟨j, hj, hj', le_of_sq_le_sq ?_ (by positivity)⟩
  norm_num at h
  linarith [sq_nonneg ‖v‖]

variable {G : Type*} [Group G]

/-- Combined length from lines 1397–1403. -/
def ell (ρ : G →* (E →ₗᵢ[ℝ] E)) (z : E) (L : G → ℝ) (R : ℝ) (g : G) : ℝ :=
  max ‖ρ g z - z‖ (Real.sqrt (L g / R))

theorem short_conjugate (ρ : G →* (E →ₗᵢ[ℝ] E)) (z : E) (L : G → ℝ)
    (hsub : ∀ a b, L (a * b) ≤ L a + L b) (hinv : ∀ a, L a⁻¹ = L a)
    {R ε : ℝ} (hR : 0 < R) (g u : G) (d : ℕ)
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → ell ρ z L R (u ^ (j*d)) ≤ ε) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 10000 ∧
      ell ρ z L R (g⁻¹ * u ^ (j*d) * g) ≤ 1.415 * ell ρ z L R g + ε := by
  obtain ⟨j, hj, hj', hv⟩ := short_power (ρ (u ^ d)) (ρ g z - z)
  refine ⟨j, hj, hj', ?_⟩
  rw [← map_pow, ← pow_mul, Nat.mul_comm d j, map_sub] at hv
  let a := u ^ (j*d)
  have ha : ell ρ z L R a ≤ ε := hsmall j hj hj'
  have hnorm (x : G) : ‖ρ x z - z‖ ≤ ell ρ z L R x := le_max_left _ _
  have hpos (x : G) : 0 ≤ ell ρ z L R x := (norm_nonneg _).trans (hnorm x)
  have hε : 0 ≤ ε := (hpos a).trans ha
  refine max_le ?_ ?_
  · have hconj : ‖ρ (g⁻¹ * a * g) z - z‖ = ‖ρ a (ρ g z) - ρ g z‖ := by
      rw [← (ρ g).norm_map (ρ (g⁻¹ * a * g) z - z), map_sub]
      change ‖(ρ g * ρ (g⁻¹ * a * g)) z - ρ g z‖ = _
      rw [← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul]
      rfl
    calc
      _ = ‖ρ a (ρ g z) - ρ g z‖ := hconj
      _ = ‖(ρ a (ρ g z) - ρ a z - (ρ g z - z)) + (ρ a z - z)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add
        (hv.trans (mul_le_mul_of_nonneg_left (hnorm g) (by norm_num))) ((hnorm a).trans ha)
  · have hword (x : G) : L x / R ≤ ell ρ z L R x ^ 2 :=
      (Real.sqrt_le_iff.mp (show Real.sqrt (L x / R) ≤ ell ρ z L R x from le_max_right _ _)).2
    have hu : L a / R ≤ ε ^ 2 :=
      (hword a).trans (pow_le_pow_left₀ (hpos a) ha 2)
    have hl : L (g⁻¹ * a * g) / R ≤ (L g / R + L a / R) + L g / R := by
      rw [← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hR.le
      refine (hsub _ _).trans (add_le_add_left ?_ _)
      exact (hsub _ _).trans_eq (by rw [hinv])
    have hg := hpos g
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hl.trans ?_⟩
    nlinarith only [hu, hword g, mul_nonneg hg hε, sq_nonneg (ell ρ z L R g)]

/-- The positive multiple used for the short conjugate preserves every
letter fixed by the original power. -/
theorem fixed_by_multiple {X : Type*} [MulAction G X] (u : G) (d j : ℕ)
    {x : X} (hx : u ^ d • x = x) : u ^ (j*d) • x = x := by
  rw [Nat.mul_comm, pow_mul]
  induction j with
  | zero => rw [pow_zero, one_smul]
  | succ j ih => rw [pow_succ, mul_smul, hx, ih]

end Six.TraceShort
end
end
