import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
