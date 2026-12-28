import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# From lists of tuples to many words

We write x for log (r/R') and E x for the log volume at R' exp x.  Thus
integration in dx is the paper's integration in dr/r.  The error terms below
are finite, uniform errors, so no interchange of asymptotic estimates and
integration is needed.  See paper.tex, lines 1797–1818 and 1837–1859.
-/

open Real MeasureTheory Set
open scoped BigOperators

namespace Six.WalkIntegral

/-- Cancelling translated intervals leaves the upper interval. The discarded
lower interval is nonnegative. This also applies to the terms in lines 2325–2330. -/
theorem cancel_upper {E : ℝ → ℝ} (hmono : Monotone E) (hn : ∀ x, 0 ≤ E x)
    {u v : ℝ} (huv : u ≤ v) (s : ℝ) :
    (∫ x in s..0, E (x + v) - E (x + u)) ≤ ∫ x in u..v, E x := by
  have hi (z : ℝ) : IntervalIntegrable (fun x => E (x + z)) volume s 0 :=
    Monotone.intervalIntegrable (fun _ _ h => hmono (add_le_add_left h _))
  rw [intervalIntegral.integral_sub (hi v) (hi u),
    intervalIntegral.integral_comp_add_right E, intervalIntegral.integral_comp_add_right E,
    zero_add, zero_add,
    intervalIntegral.integral_interval_sub_interval_comm' hmono.intervalIntegrable
      hmono.intervalIntegrable hmono.intervalIntegrable]
  exact sub_le_self _ (intervalIntegral.integral_nonneg_of_forall (by linarith) hn)

/-- Equation in lines 1849–1852. Here u, v and H are the logarithms of the
three scale factors, and s is the logarithm of the lower cutoff relative to R'. -/
theorem cancel {E : ℝ → ℝ} (hmono : Monotone E) (hn : ∀ x, 0 ≤ E x)
    {u v H : ℝ} (huv : u ≤ v) (hv : v ≤ H) (s : ℝ) :
    (∫ x in s..0, E (x + v) - E (x + u)) ≤ (v - u) * E H := by
  refine (cancel_upper hmono hn huv s).trans ?_
  have hc : IntervalIntegrable (fun _ => E H) volume u v := intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on huv hmono.intervalIntegrable hc
    (fun _ hx => hmono (hx.2.trans hv))
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

/-- A finite family of stabiliser and reading inequalities.  The auxiliary
list and centraliser terms need not be measurable.  Only monotonicity and
nonnegativity of log volume are used in the integration. -/
theorem ahead {n : ℕ} {E D : ℝ → ℝ} {C : Fin n → ℝ → ℝ}
    {u v : Fin n → ℝ} {h H p a δ ε ζ : ℝ}
    (hmono : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hh : 0 ≤ h) (hhH : h ≤ H) (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ H)
    (ha : 0 < a)
    (hlist : ∀ x ∈ Icc (-100 : ℝ) 0, p * exp (a * x) - δ ≤ D x)
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0,
      n * D x ≤ E (x + h) - E x + ∑ i, C i x + ε)
    (hread : ∀ i, ∀ x ∈ Icc (-100 : ℝ) 0, C i x ≤ E (x + v i) - E (x + u i) + ζ) :
    n * p * (1 - exp (-100 * a)) / a ≤
      (h + ∑ i, (v i - u i)) * E H + 100 * (ε + n * (ζ + δ)) := by
  let B : ℝ := ε + n * (ζ + δ)
  let g : Fin n → ℝ → ℝ := fun i x => E (x + v i) - E (x + u i)
  have hi (z : ℝ) : IntervalIntegrable (fun x => E (x + z)) volume (-100) 0 :=
    Monotone.intervalIntegrable (fun _ _ hxy => hmono (add_le_add_left hxy _))
  have hg (i : Fin n) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (g i) volume (-100) 0 := (hi _).sub (hi _)
  have hs : IntervalIntegrable (fun x => ∑ i, g i x) volume (-100) 0 := by
    rw [show (fun x => ∑ i, g i x) = ∑ i, g i by funext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ hg
  have h₀ := (hi h).sub (hi 0)
  have hB : IntervalIntegrable (fun _ => B) volume (-100) 0 := intervalIntegrable_const
  have hl : IntervalIntegrable (fun x => (n : ℝ) * p * exp (a * x)) volume (-100) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hcompare := intervalIntegral.integral_mono_on (by norm_num : (-100 : ℝ) ≤ 0) hl
    ((h₀.add hs).add hB) (by
      intro x hx
      have hsum : ∑ i, C i x ≤ ∑ i, (g i x + ζ) :=
        Finset.sum_le_sum fun i _ => hread i x hx
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      dsimp only [B]
      rw [add_zero]
      linarith only [hsum, hstab x hx, mul_le_mul_of_nonneg_left (hlist x hx)
        (Nat.cast_nonneg (α := ℝ) n)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp ha.ne',
    integral_exp, mul_zero, exp_zero, smul_eq_mul,
    intervalIntegral.integral_add (h₀.add hs) hB, intervalIntegral.integral_add h₀ hs,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum hg] at hcompare
  have hsum : ∑ i, (∫ x in (-100 : ℝ)..0, g i x) ≤ ∑ i, (v i - u i) * E H :=
    Finset.sum_le_sum fun i _ => cancel hmono hn (huv i) (hv i) _
  rw [← Finset.sum_mul] at hsum
  have hfirst := cancel hmono hn hh hhH (-100)
  rw [sub_zero] at hfirst
  rw [show a * (-100) = -100 * a by ring] at hcompare
  dsimp only [B] at hcompare
  rw [div_eq_mul_inv]
  linarith only [hcompare, hsum, hfirst]




/-- The stabiliser radii from line 1839, in units of the varying radius. -/
noncomputable def A (i : ℕ) : ℝ := 4.86 * 1.415 ^ i - 2.445

theorem radius_gap (i : ℕ) : 1.415 * A i + 0.001 ≤ A (i + 1) - 1 := by
  unfold A
  rw [pow_succ]
  linarith

private theorem scales (i : Fin 4) :
    0 < A i ∧ 4.246 * A i ≤ 49 := by
  fin_cases i <;> norm_num [A]

private theorem cost_log : log (A 4) + 4 * log 4.246 ≤ 8.64 := by
  have he : (2.718 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h₁ : log (A 4) ≤ 2.84 := by
    apply (log_le_iff_le_exp (by norm_num [A] : 0 < A 4)).2
    rw [show (2.84 : ℝ) = 1 + 1 + 0.84 by norm_num, exp_add, exp_add]
    refine le_trans ?_ (mul_le_mul (mul_le_mul he he (by norm_num) (exp_pos _).le)
      (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.84) 5)
      (by positivity) (by positivity))
    norm_num [A, Finset.sum_range_succ, Nat.factorial]
  have h₂ : log 4.246 ≤ 1.45 := by
    apply (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4.246)).2
    rw [show (1.45 : ℝ) = 1 + 0.45 by norm_num, exp_add]
    refine le_trans ?_ (mul_le_mul he
      (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.45) 4)
      (by positivity) (by positivity))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private theorem exp_eight : 6.4 * 9 * 49 ≤ exp 8 := by
  rw [show (8 : ℝ) = ↑(8 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283)
    exp_one_gt_d9.le 8)

private theorem supply_coeff :
    11.768 ≤ 4 * 0.447 * exp (-0.08 * log (6.4 * 9 * 49)) * (1 - exp (-8)) / 0.08 := by
  have h₁ : 0.5268 ≤ exp (-0.08 * log (6.4 * 9 * 49)) := by
    have hlog := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6.4 * 9 * 49)).2 exp_eight
    refine le_trans (b := exp (-1 + 0.36)) ?_ (exp_le_exp.2 (by linarith))
    rw [exp_add]
    refine le_trans ?_ (mul_le_mul exp_neg_one_gt_d9.le
      (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.36) 4)
      (by positivity) (exp_pos _).le)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h₂ : 0.9996 ≤ 1 - exp (-8) := by
    rw [exp_neg]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6.4 * 9 * 49) exp_eight
    rw [one_div, one_div] at h
    linarith
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.08)).2
  linarith only [mul_le_mul h₁ h₂ (by norm_num) (exp_pos _).le]

/-- The four-step word supply bound, lines 1844–1859, with an explicit
error budget. In the application T is tⱼ L. The lower bound on D combines
the past power estimate (1805) and the entropy estimate (1817). -/
theorem ahead_four {E D : ℝ → ℝ} {C : Fin 4 → ℝ → ℝ}
    {T δ ε ζ : ℝ} (hmono : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hT : 0 < T) (herr : ε + 4 * (ζ + δ) ≤ 0.0001 * T)
    (hlist : ∀ x ∈ Icc (-100 : ℝ) 0,
      0.447 * T * exp (0.08 * (x - log (6.4 * 9 * 49))) - δ ≤ D x)
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0,
      4 * D x ≤ E (x + log (A 4)) - E x + ∑ i, C i x + ε)
    (hread : ∀ i, ∀ x ∈ Icc (-100 : ℝ) 0,
      C i x ≤ E (x + log (4.246 * A i)) - E (x + log (A i)) + ζ) :
    1.36 * T < E (log 49) := by
  have hu (i : Fin 4) : log (A i) ≤ log (4.246 * A i) := by
    have hi := (scales i).1
    exact log_le_log hi (by linarith)
  have hv (i : Fin 4) : log (4.246 * A i) ≤ log 49 := by
    have hi := (scales i).1
    exact log_le_log (by positivity) (scales i).2
  have h := ahead (n := 4) (h := log (A 4)) (H := log 49)
    (u := fun i => log (A i)) (v := fun i => log (4.246 * A i))
    (a := 0.08) (p := 0.447 * T * exp (-0.08 * log (6.4 * 9 * 49))) (δ := δ)
    (C := C) (D := D) (ε := ε) (ζ := ζ) hmono hn
    (log_nonneg (by norm_num [A])) (log_le_log (by norm_num [A]) (by norm_num [A]))
    hu hv (by norm_num) (by
      intro x hx
      refine le_trans (le_of_eq ?_) (hlist x hx)
      rw [mul_assoc (0.447 * T), ← exp_add,
        show -0.08 * log (6.4 * 9 * 49) + 0.08 * x =
          0.08 * (x - log (6.4 * 9 * 49)) by ring])
    (by simpa only [Nat.cast_ofNat] using hstab) hread
  have hdiff (i : Fin 4) : log (4.246 * A i) - log (A i) = log 4.246 := by
    rw [log_mul (by norm_num) (scales i).1.ne', add_sub_cancel_right]
  simp only [hdiff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, show (-100 : ℝ) * 0.08 = -8 by norm_num] at h
  have hc := (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.08)).1 supply_coeff
  have hb := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.08)).1 h
  linarith only [hb, mul_le_mul_of_nonneg_right hc hT.le,
    mul_le_mul_of_nonneg_right cost_log (hn (log 49)), herr, hT]

end Six.WalkIntegral
