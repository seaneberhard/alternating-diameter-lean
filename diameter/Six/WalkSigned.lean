import Six.WalkIntegral

/-!
# The six signed intervals

For paper.tex lines 2310–2344, 2599–2608, 2830–2835 and 3246. We prove
the bound 6.652 by regrouping endpoints, avoiding a search over thresholds.
Write a,b,d,e,k for Aᵢ, cᵢ Aᵢ, 2.46 Aᵢ, 2.46 cᵢ Aᵢ, kᵢ Aᵢ respectively.
The interval from 1 to a₀ pays for the reversed intervals from d₀ to a₁,
d₁ to a₂ and b₀ to a₃. The interval from b₀ to a₄ pays for the remaining
reversal from b₂ to k₁. All thirteen other pairs are increasing.
-/

open Real MeasureTheory Set Six.WalkIntegral
open scoped BigOperators

namespace Six.WalkSigned
noncomputable section

def c (i : ℕ) : ℝ := if i < 3 then 5.5 else if i = 3 then 4 else if i = 4 then 2.65 else 1.8

/-- Round the long radius upwards. -/
def K (i : ℕ) : ℝ :=
  if i < 3 then 8.6083 else if i = 3 then 6.5073 else if i = 4 then 4.639 else 3.4899

def b (i : ℕ) : ℝ := c i * A i
def d (i : ℕ) : ℝ := 2.46 * A i
def e (i : ℕ) : ℝ := 2.46 * b i
def k (i : ℕ) : ℝ := K i * A i

theorem radii (i : ℕ) (hi : i < 6) :
    0 < A i ∧ 1 ≤ c i ∧ c i ≤ K i ∧ 1.42 * √(1 + c i + c i ^ 2) ≤ K i := by
  have hs : 1.42 ^ 2 * (1 + c i + c i ^ 2) ≤ K i ^ 2 := by
    interval_cases i <;> norm_num [c, K]
  have hp : 0 < A i ∧ 1 ≤ c i ∧ c i ≤ K i := by
    interval_cases i <;> norm_num [c, K, A]
  refine ⟨hp.1, hp.2.1, hp.2.2, ?_⟩
  apply le_of_sq_le_sq _ (by linarith [hp.2.1, hp.2.2])
  rw [mul_pow, Real.sq_sqrt (by nlinarith [hp.2.1])]
  exact hs

/-- The primitive is evaluated at a ratio of radii. -/
def W (E : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..log x, E t

def G (E : ℝ → ℝ) (x : ℝ) := W E x - log x * E (log 112)

def total (F : ℝ → ℝ) : ℝ :=
  F (A 6) - F 1 + ∑ i ∈ Finset.range 6,
    (F (k i) - F (b i) + (F (e i) - F (d i)) - (F (b i) - F (A i)))

theorem W_sub {E : ℝ → ℝ} (hm : Monotone E) (y x : ℝ) :
    W E y - W E x = ∫ t in log x..log y, E t :=
  intervalIntegral.integral_interval_sub_left hm.intervalIntegrable hm.intervalIntegrable

private theorem above {E : ℝ → ℝ} (hm : Monotone E) {x y z : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    G E y - G E x ≤ (log y - log x) * (E (log z) - E (log 112)) := by
  have h := intervalIntegral.integral_mono_on (log_le_log hx hxy) hm.intervalIntegrable
    (show IntervalIntegrable (fun _ => E (log z)) volume (log x) (log y)
      from intervalIntegrable_const) (fun _ ht => hm (ht.2.trans (log_le_log (hx.trans_le hxy) hyz)))
  rw [← W_sub hm, intervalIntegral.integral_const, smul_eq_mul] at h
  unfold G
  linarith only [h]

private theorem below {E : ℝ → ℝ} (hm : Monotone E) {x y z : ℝ}
    (hz : 0 < z) (hzx : z ≤ x) (hxy : x ≤ y) :
    (log y - log x) * (E (log z) - E (log 112)) ≤ G E y - G E x := by
  have h := intervalIntegral.integral_mono_on (log_le_log (hz.trans_le hzx) hxy)
    (show IntervalIntegrable (fun _ => E (log z)) volume (log x) (log y)
      from intervalIntegrable_const) hm.intervalIntegrable
    (fun _ ht => hm ((log_le_log hz hzx).trans ht.1))
  rw [← W_sub hm, intervalIntegral.integral_const, smul_eq_mul] at h
  unfold G
  linarith only [h]

private theorem down {E : ℝ → ℝ} (hm : Monotone E) (x y : ℝ)
    (h : 0 < x ∧ x ≤ y ∧ y ≤ 112) : G E y ≤ G E x := by
  simpa only [sub_self, mul_zero, sub_nonpos] using above hm h.1 h.2.1 h.2.2

private theorem first_group {E : ℝ → ℝ} (hm : Monotone E) :
    G E (A 0) - G E 1 ≤ G E (d 0) - G E (A 1) +
      (G E (d 1) - G E (A 2)) + (G E (b 0) - G E (A 3)) := by
  have h : log (d 0 / A 1 * (d 1 / A 2) * (b 0 / A 3)) ≤ log (A 0) :=
    log_le_log (by norm_num [d, b, A, c]) (by norm_num [d, b, A, c])
  rw [log_mul (by norm_num [d, A]) (by norm_num [b, c, A]),
    log_mul (by norm_num [d, A]) (by norm_num [d, A]),
    log_div (by norm_num [d, A]) (by norm_num [A]),
    log_div (by norm_num [d, A]) (by norm_num [A]),
    log_div (by norm_num [b, c, A]) (by norm_num [A])] at h
  have ha := above hm (x := 1) (y := A 0) (z := A 0) (by norm_num)
    (by norm_num [A]) le_rfl
  rw [log_one] at ha
  have h₀ := below hm (x := A 1) (y := d 0) (z := A 0)
    (by norm_num [A]) (by norm_num [A]) (by norm_num [d, A])
  have h₁ := below hm (x := A 2) (y := d 1) (z := A 0)
    (by norm_num [A]) (by norm_num [A]) (by norm_num [d, A])
  have h₂ := below hm (x := A 3) (y := b 0) (z := A 0)
    (by norm_num [A]) (by norm_num [A]) (by norm_num [b, A, c])
  have hq := mul_le_mul_of_nonpos_right h (sub_nonpos.mpr
    (hm (log_le_log (by norm_num [A] : 0 < A 0) (by norm_num [A] : A 0 ≤ 112))))
  linarith only [ha, h₀, h₁, h₂, hq]

private theorem second_group {E : ℝ → ℝ} (hm : Monotone E) :
    G E (A 4) - G E (b 0) ≤ G E (b 2) - G E (k 1) := by
  have h : log (b 2 / k 1) ≤ log (A 4 / b 0) :=
    log_le_log (by norm_num [b, c, k, K, A]) (by norm_num [b, c, k, K, A])
  rw [log_div (by norm_num [b, c, A]) (by norm_num [k, K, A]),
    log_div (by norm_num [A]) (by norm_num [b, c, A])] at h
  have ha := above hm (x := b 0) (y := A 4) (z := A 4) (by norm_num [b, c, A])
    (by norm_num [b, c, A]) le_rfl
  have hb := below hm (x := k 1) (y := b 2) (z := A 4)
    (by norm_num [A]) (by norm_num [k, K, A]) (by norm_num [k, K, b, c, A])
  have hq := mul_le_mul_of_nonpos_right h (sub_nonpos.mpr
    (hm (log_le_log (by norm_num [A] : 0 < A 4) (by norm_num [A] : A 4 ≤ 112))))
  linarith only [ha, hb, hq]

private theorem total_G {E : ℝ → ℝ} (hm : Monotone E) : total (G E) ≤ 0 := by
  unfold total
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith only [first_group hm, second_group hm,
    down hm (d 2) (k 0) (by norm_num [d, k, K, A]),
    down hm (b 1) (A 5) (by norm_num [b, c, A]),
    down hm (b 1) (e 0) (by norm_num [b, e, c, A]),
    down hm (d 3) (A 6) (by norm_num [d, A]),
    down hm (b 2) (e 1) (by norm_num [b, e, c, A]),
    down hm (d 4) (k 3) (by norm_num [d, k, K, A]),
    down hm (b 3) (e 2) (by norm_num [b, e, c, A]),
    down hm (b 3) (e 3) (by norm_num [b, e, c, A]),
    down hm (b 4) (k 4) (by norm_num [b, c, k, K, A]),
    down hm (b 4) (e 4) (by norm_num [b, e, c, A]),
    down hm (b 5) (k 5) (by norm_num [b, c, k, K, A]),
    down hm (b 5) (e 5) (by norm_num [b, e, c, A]),
    down hm (d 5) (k 2) (by norm_num [d, k, K, A])]


private theorem total_log : total log ≤ 6.652 := by
  have hu (i : ℕ) (hi : i ∈ Finset.range 6) : 0 < K i / c i := by
    obtain ⟨_, hc, hk, _⟩ := radii i (Finset.mem_range.mp hi)
    exact div_pos (by linarith) (by linarith)
  have hp : 0 < ∏ i ∈ Finset.range 6, K i / c i := Finset.prod_pos hu
  have h : total log = log (A 6 * ∏ i ∈ Finset.range 6, K i / c i) := by
    unfold total
    rw [log_mul (by norm_num [A]) hp.ne', log_one, sub_zero,
      log_prod (fun i hi => (hu i hi).ne')]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨ha, hc, hk, _⟩ := radii i (Finset.mem_range.mp hi)
    have hcp : 0 < c i := by linarith
    have hkp : 0 < K i := by linarith
    unfold b d e k b
    rw [log_mul hkp.ne' ha.ne', log_mul hcp.ne' ha.ne',
      log_mul (by norm_num) (mul_pos hcp ha).ne',
      log_mul hcp.ne' ha.ne', log_mul (by norm_num) ha.ne',
      log_div hkp.ne' hcp.ne']
    ring
  rw [h]
  apply (log_le_iff_le_exp (mul_pos (by norm_num [A]) hp)).2
  rw [show (6.652 : ℝ) = ↑(6 : ℕ) * (1 : ℝ) + 0.652 by norm_num, exp_add, exp_nat_mul]
  refine le_trans ?_ (mul_le_mul
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) exp_one_gt_d9.le 6)
    (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.652) 6) (by positivity) (by positivity))
  norm_num [A, K, c, Finset.prod_range_succ, Finset.sum_range_succ, Nat.factorial]

/-- The numerical estimate in lines 2333–2337 holds for every nonnegative
increasing function, with the radii rounded upwards as in `radii`. -/
theorem signed {E : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x) :
    total (W E) ≤ 6.652 * E (log 112) := by
  have hid : total (G E) = total (W E) - total log * E (log 112) := by
    unfold total G
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  exact le_trans (sub_nonpos.mp (hid ▸ total_G hm : total (W E) - total log * E (log 112) ≤ 0))
    (mul_le_mul_of_nonneg_right total_log (hn _))


private theorem shift {E : ℝ → ℝ} (hm : Monotone E) (z u v : ℝ) :
    IntervalIntegrable (fun x => E (x + z)) volume u v :=
  Monotone.intervalIntegrable (fun _ _ hxy => hm (add_le_add_left hxy _))

/-- Use the coset reading estimate over the whole range and the short
reading estimate only over its upper end. The second integral is signed,
as in the two-line estimate of paper.tex, lines 2326–2330. -/
theorem coset {E C : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hmc : Monotone C) (hnc : ∀ x, 0 ≤ C x)
    {u v w m ζ θ : ℝ} (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hmul : 0 < m)
    (hread : ∀ x ∈ Icc (-100 : ℝ) 0, 2 * C (x + log u) ≤
      C (x + log v) + (E (x + log w) - E (x + log v)) + ζ)
    (hshort : ∀ x ∈ Icc (log u) (log v), C x ≤ E (x + log m) - E x + θ) :
    (∫ x in (-100 : ℝ)..0, C (x + log u)) ≤
      W E w - W E v + (W E (m * v) - W E (m * u)) - (W E v - W E u)
       + 100 * ζ + (log v - log u) * θ := by
  have hv := hu.trans_le huv
  have hu' := log_le_log hu huv
  have hv' := log_le_log hv hvw
  have hcu := shift hmc (log u) (-100) 0
  have hcv := shift hmc (log v) (-100) 0
  have he := (shift hm (log w) (-100) 0).sub (shift hm (log v) (-100) 0)
  have hz : IntervalIntegrable (fun _ => ζ) volume (-100) 0 := intervalIntegrable_const
  have hlong := intervalIntegral.integral_mono_on (by norm_num : (-100 : ℝ) ≤ 0)
    (hcu.const_mul 2) ((hcv.add he).add hz) hread
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hcv.add he) hz,
    intervalIntegral.integral_add hcv he, intervalIntegral.integral_const, smul_eq_mul] at hlong
  have hdiff := cancel_upper hmc hnc hu' (-100)
  rw [intervalIntegral.integral_sub hcv hcu] at hdiff
  have hinter := cancel_upper hm hn hv' (-100)
  rw [← W_sub hm] at hinter
  have hen : IntervalIntegrable E volume (log u) (log v) := hm.intervalIntegrable
  have ht : IntervalIntegrable (fun _ => θ) volume (log u) (log v) := intervalIntegrable_const
  have hem := shift hm (log m) (log u) (log v)
  have htop := intervalIntegral.integral_mono_on hu' hmc.intervalIntegrable
    ((hem.sub hen).add ht) hshort
  rw [intervalIntegral.integral_add (hem.sub hen) ht, intervalIntegral.integral_sub hem hen,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_comp_add_right,
    add_comm (log u), add_comm (log v), ← log_mul hmul.ne' hu.ne',
    ← log_mul hmul.ne' hv.ne', ← W_sub hm, ← W_sub hm] at htop
  linarith only [hlong, hdiff, hinter, htop]


/-- The exact long radius in line 2319, in units of the varying r. -/
def long (i : ℕ) : ℝ := 1.42 * √(1 + c i + c i ^ 2) * A i

set_option maxHeartbeats 180000 in
private theorem at_scale {E C : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hmc : Monotone C) (hnc : ∀ x, 0 ≤ C x) {ζ θ : ℝ} (hθ : 0 ≤ θ)
    {i : ℕ} (hi : i < 6)
    (hread : ∀ x ∈ Icc (-100 : ℝ) 0, 2 * C (x + log (A i)) ≤
      C (x + log (b i)) + (E (x + log (long i)) - E (x + log (b i))) + ζ)
    (hshort : ∀ x ∈ Icc (log (A i)) (log (b i)), C x ≤ E (x + log 2.46) - E x + θ) :
    (∫ x in (-100 : ℝ)..0, C (x + log (A i))) ≤
      W E (k i) - W E (b i) + (W E (e i) - W E (d i)) - (W E (b i) - W E (A i))
       + (100 * ζ + 2 * θ) := by
  obtain ⟨ha, hc, hk, hs⟩ := radii i hi
  have hab : A i ≤ b i := by unfold b; exact le_mul_of_one_le_left ha.le hc
  have hbk : b i ≤ k i := by unfold b k; exact mul_le_mul_of_nonneg_right hk ha.le
  have hlong : log (long i) ≤ log (k i) := by
    unfold long k
    have hc' := zero_lt_one.trans_le hc
    exact log_le_log (by positivity) (mul_le_mul_of_nonneg_right hs ha.le)
  have hl : log (b i) - log (A i) ≤ 2 := by
    rw [b, log_mul (zero_lt_one.trans_le hc).ne' ha.ne', add_sub_cancel_right]
    apply (log_le_iff_le_exp (zero_lt_one.trans_le hc)).2
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by norm_num) exp_one_gt_d9.le)
    unfold c; split_ifs <;> norm_num
  have h := coset hm hn hmc hnc ha hab hbk (by norm_num : (0 : ℝ) < 2.46)
    (u := A i) (v := b i) (w := k i) (ζ := ζ) (θ := θ) (by
      intro x hx
      refine le_trans (hread x hx) ?_
      have hx' : E (x + log (long i)) ≤ E (x + log (k i)) := hm (by linarith only [hlong])
      linarith only [hx']) hshort
  unfold d e
  linarith only [h, mul_le_mul_of_nonneg_right hl hθ]

/-- Word supply from six scales, retaining the exponent and the normalisation
in the list bound as parameters. In lines 2830–2835 one takes
p = .447 (tⱼ L) exp(−a log(3.05 · 112 Dⱼ √dⱼ)). This estimate is retained in
the last section at line 3246. -/
theorem ahead_six {E C D : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hmc : Monotone C) (hnc : ∀ x, 0 ≤ C x)
    {p a δ ε ζ θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ)
    (hlist : ∀ x ∈ Icc (-100 : ℝ) 0, p * exp (a * x) - δ ≤ D x)
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0, 6 * D x ≤
      E (x + log (A 6)) - E x + ∑ i ∈ Finset.range 6, C (x + log (A i)) + ε)
    (hread : ∀ i < 6, ∀ x ∈ Icc (-100 : ℝ) 0, 2 * C (x + log (A i)) ≤
      C (x + log (b i)) + (E (x + log (long i)) - E (x + log (b i))) + ζ)
    (hshort : ∀ i < 6, ∀ x ∈ Icc (log (A i)) (log (b i)),
      C x ≤ E (x + log 2.46) - E x + θ) :
    6 * p * (1 - exp (-100 * a)) / a ≤
      6.652 * E (log 112) + 100 * (ε + 6 * (ζ + δ)) + 12 * θ := by
  let g : ℕ → ℝ → ℝ := fun i x => C (x + log (A i))
  have hg (i : ℕ) (_ : i ∈ Finset.range 6) : IntervalIntegrable (g i) volume (-100) 0 :=
    shift hmc _ _ _
  have hs : IntervalIntegrable (fun x => ∑ i ∈ Finset.range 6, g i x) volume (-100) 0 := by
    rw [show (fun x => ∑ i ∈ Finset.range 6, g i x) = ∑ i ∈ Finset.range 6, g i by
          funext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum (Finset.range 6) hg
  have he := (shift hm (log (A 6)) (-100) 0).sub (shift hm (log 1) (-100) 0)
  have hB : IntervalIntegrable (fun _ => ε + 6 * δ) volume (-100) 0 := intervalIntegrable_const
  have hl : IntervalIntegrable (fun x => 6 * p * exp (a * x)) volume (-100) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hcompare := intervalIntegral.integral_mono_on (by norm_num : (-100 : ℝ) ≤ 0) hl
    ((he.add hs).add hB) (by
      intro x hx
      dsimp only [g]
      rw [log_one, add_zero]
      linarith only [hstab x hx, hlist x hx])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp ha.ne',
    integral_exp, mul_zero, exp_zero, smul_eq_mul,
    intervalIntegral.integral_add (he.add hs) hB, intervalIntegral.integral_add he hs,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum hg,
    show a * (-100) = -100 * a by ring] at hcompare
  have hstart := cancel_upper hm hn
    (log_le_log (by norm_num : (0 : ℝ) < 1) (by norm_num [A] : 1 ≤ A 6)) (-100)
  rw [← W_sub hm] at hstart
  have hsum := Finset.sum_le_sum (s := Finset.range 6) (fun i hi =>
    at_scale hm hn hmc hnc hθ (Finset.mem_range.mp hi) (hread i (Finset.mem_range.mp hi))
      (hshort i (Finset.mem_range.mp hi)))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  have hbound := signed hm hn
  unfold total at hbound
  dsimp only [g] at hcompare
  rw [div_eq_mul_inv]
  linarith only [hcompare, hstart, hsum, hbound]

end
end Six.WalkSigned
