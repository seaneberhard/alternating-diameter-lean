import Six.NestTree
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Supplying successive laws for nested routing

Paper lines 1035–1044. We use the actual rounded accuracy levels, prove
termination and sum the costs of the conversions. The common constant C
bounds the two local costs after the powers of k and log n are removed.
-/

noncomputable section
namespace Six.NestSupply
open Real Finset Filter Six.NestTree

def accuracy (L : ℝ) (k : ℕ) : ℕ := ⌈1000 * (2:ℝ)^turns k * L⌉₊

def K (n : ℝ) : ℕ → ℕ
  | 0 => ⌈n ^ (0.0305 : ℝ)⌉₊
  | j+1 => 4 * accuracy (log n) (K n j)

def Active (n : ℝ) (k₀ m : ℕ) : Prop :=
  ∀ j < m, k₀ < accuracy (log n) (K n j)

def cost (n C : ℝ) (m : ℕ) : ℝ :=
  ((K n 0 : ℝ)^3 * (C * (log n)^2)) *
    ∏ j ∈ range m, ((K n (j+1) : ℝ)^4 * (C * (log n)^2))

structure Room (n C : ℝ) : Prop where
  n_one : 1 ≤ n
  L_one : 1 ≤ log n
  E_three : 3 ≤ log (log n)
  step : 4 * log 4004 ≤ log (log n)
  charge : log C ≤ log (log n)
  absorb : 40000 * log (log n)^2 ≤ log n

variable {n C : ℝ} {m k₀ : ℕ}

theorem eventually_room (C : ℝ) : ∀ᶠ n : ℕ in atTop, Room n C := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).const_mul_left
    40000).bound zero_lt_one
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := tendsto_log_atTop.comp hn
  have he := tendsto_log_atTop.comp hl
  filter_upwards [hn.eventually_ge_atTop 1, hl.eventually_ge_atTop 1,
    he.eventually_ge_atTop 3, he.eventually_ge_atTop (4 * log 4004),
    he.eventually_ge_atTop (log C), hl.eventually h] with n h1 h2 h3 h4 h5 h6
  refine ⟨h1,h2,h3,h4,h5,?_⟩
  have pos : 0 ≤ log (n:ℝ) := log_nonneg h1
  have aux : |40000 * log (log (n:ℝ)) ^ (2:ℝ)| ≤ log (n:ℝ) := by
    simpa only [Function.comp_apply, norm_eq_abs, one_mul, rpow_one, abs_of_nonneg pos] using h6
  rw [rpow_two] at aux
  exact (le_abs_self _).trans aux

theorem K_pos (h : Room n C) (j : ℕ) : 0 < (K n j : ℝ) := by
  have hn := zero_lt_one.trans_le h.n_one
  have hl := zero_lt_one.trans_le h.L_one
  cases j with
  | zero => rw [K]; exact lt_of_lt_of_le (rpow_pos_of_pos hn _) (Nat.le_ceil _)
  | succ j =>
    rw [K,accuracy,Nat.cast_mul]
    exact mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) (Nat.le_ceil _))

theorem initial (h : Room n C) :
    log (K n 0) ≤ 0.0305 * log n + log (log n) := by
  have hn := zero_lt_one.trans_le h.n_one
  have one : 1 ≤ n^(0.0305:ℝ) := one_le_rpow h.n_one (by norm_num)
  have upper : (K n 0 : ℝ) ≤ n^(0.0305:ℝ) * 2 := by
    rw [K]
    exact (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans (by linarith)
  have ht := log_le_log (K_pos h 0) upper
  rw [log_mul (by positivity) (by norm_num), log_rpow hn] at ht
  linarith only [ht, h.E_three, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Including the ceiling, each log-size has an additive error at most
5/4 times the iterated logarithm. -/
theorem step_log (h : Room n C) (j : ℕ) :
    log (K n (j+1)) ≤ log (K n j) / 4 + 5/4 * log (log n) := by
  let d := (2:ℝ)^turns (K n j)
  have hd : 1 ≤ d := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hl := zero_lt_one.trans_le h.L_one
  have hp : 0 < d := zero_lt_one.trans_le hd
  have hd4 : d^4 ≤ (K n j : ℝ) := by
    unfold d
    exact_mod_cast turns_cost (Nat.cast_pos.mp (K_pos h j))
  have hdlog := log_le_log (by positivity) hd4
  rw [log_pow, Nat.cast_ofNat] at hdlog
  have hu : (K n (j+1) : ℝ) ≤ 4004 * (d * log n) := by
    have one : 1 ≤ d * log n := one_le_mul_of_one_le_of_one_le hd h.L_one
    rw [K,accuracy,Nat.cast_mul,Nat.cast_ofNat]
    have ceil := Nat.ceil_lt_add_one (show 0 ≤ 1000 * d * log n by positivity)
    change 4 * (⌈1000 * d * log n⌉₊ : ℝ) ≤ _
    linarith only [one,ceil]
  have ht := log_le_log (K_pos h (j+1)) hu
  rw [log_mul (by norm_num) (by positivity), log_mul hp.ne' hl.ne'] at ht
  linarith only [ht,hdlog,h.step]

theorem active_lower (h : Room n C) (hk : (log n)^2 ≤ k₀)
    (a : Active n k₀ m) {j : ℕ} (hj : j < m) :
    2*log (log n) ≤ log (K n (j+1)) := by
  have l := zero_lt_one.trans_le h.L_one
  have le : (log n)^2 ≤ (K n (j+1) : ℝ) := by
    apply hk.trans
    apply Nat.cast_le.mpr
    rw [K]
    have := a j hj
    omega
  simpa using log_le_log (by positivity) le

theorem active_decreases (h : Room n C) (hk : (log n)^2 ≤ k₀)
    (a : Active n k₀ m) {j : ℕ} (hj : j < m) :
    K n (j+1) < K n j := by
  have lt : log (K n (j+1)) < log (K n j) := by
    linarith only [active_lower h hk a hj, step_log h j, h.E_three]
  exact Nat.cast_lt.mp ((log_lt_log_iff (K_pos h _) (K_pos h _)).mp lt)


/-- The centered logarithm contracts by a factor of four. -/
theorem contraction (h : Room n C) (m : ℕ) :
    4^m * (log (K n m) - 5/3 * log (log n)) ≤
      log (K n 0) - 5/3 * log (log n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [step_log h m]

theorem steps (h : Room n C) (hk : (log n)^2 ≤ k₀)
    (a : Active n k₀ m) : (m : ℝ) ≤ 2 * log (log n) := by
  cases m with
  | zero => simp only [Nat.cast_zero]; linarith only [h.E_three]
  | succ m =>
    have h1 : 1 ≤ log (K n (m+1)) - 5/3 * log (log n) := by
      linarith only [active_lower h hk a (Nat.lt_succ_self m),h.E_three]
    have he : (4:ℝ)^(m+1) ≤ log n := by
      apply le_trans (le_mul_of_one_le_right (by positivity) h1)
      apply le_trans (contraction h (m+1))
      linarith only [initial h,h.E_three,h.L_one]
    have hl := log_le_log (by positivity) he
    rw [log_pow] at hl
    have h4 : (1:ℝ)/2 ≤ log 4 := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [hl,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (m+1))]

theorem stops (h : Room n C) (hk : (log n)^2 ≤ k₀) :
    ∃ m, Active n k₀ m ∧ accuracy (log n) (K n m) ≤ k₀ ∧
      (m:ℝ) ≤ 2 * log (log n) := by
  have halt : ∃ m, accuracy (log n) (K n m) ≤ k₀ := by
    by_contra! hn
    obtain ⟨m,hm⟩ := exists_nat_gt (2 * log (log n))
    exact hm.not_ge (steps h hk (fun j _ => hn j))
  have a : Active n k₀ (Nat.find halt) := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min halt hj)
  exact ⟨_,a,Nat.find_spec halt,steps h hk a⟩

/-- Sum the recurrence with the final term retained. This bound is valid
for every prefix, whether or not the threshold has been reached. -/
theorem geometric (h : Room n C) (m : ℕ) :
    3 * (∑ j ∈ range m, log (K n (j+1))) + log (K n m) ≤
      log (K n 0) + 5 * m * log (log n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, step_log h m]

theorem sum_levels (h : Room n C) (hk : (log n)^2 ≤ k₀) (a : Active n k₀ m) :
    (∑ j ∈ range (m+1), log (K n j)) ≤
      4/3 * log (K n 0) + 10/3 * log (log n)^2 := by
  rw [sum_range_succ']
  have hm := mul_le_mul_of_nonneg_right (steps h hk a) (log_nonneg h.L_one)
  linarith only [hm,geometric h m,log_natCast_nonneg (K n m)]

private theorem cost_formula (h : Room n C) (hc : 0 < C) (m : ℕ) :
    log (cost n C m) = 4 * (∑ j ∈ range (m+1), log (K n j)) - log (K n 0) +
      (m+1:ℝ) * (log C + 2 * log (log n)) := by
  have hl := zero_lt_one.trans_le h.L_one
  have hp := K_pos h
  have pos (j : ℕ) : 0 < (K n (j+1) : ℝ)^4 * (C * (log n)^2) :=
    mul_pos (pow_pos (hp (j+1)) _) (by positivity)
  have pc := mul_pos (pow_pos (hp 0) 3) (show 0 < C * (log n)^2 by positivity)
  unfold cost
  rw [log_mul pc.ne' (prod_pos (fun j _ => pos j)).ne',
    log_mul (pow_pos (hp 0) 3).ne' (by positivity), log_pow,log_prod (fun j _ => (pos j).ne'),
    sum_range_succ' (fun j => log (K n j))]
  have per (j : ℕ) :
      log ((K n (j+1) : ℝ)^4 * (C * (log n)^2)) =
      4 * log (K n (j+1)) + log (C * (log n)^2) := by
    rw [log_mul (pow_pos (hp (j+1)) 4).ne' (by positivity), log_pow, Nat.cast_ofNat]
  simp_rw [per]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    log_mul hc.ne' (by positivity), log_pow]
  push_cast
  ring

/-- Line 1043. The initial routing is charged a cube, all subsequent
conversions a fourth power. The estimate also holds at earlier exits. -/
theorem cost_bound (h : Room n C) (hc : 0 < C) (hk : (log n)^2 ≤ k₀)
    (a : Active n k₀ m) : cost n C m ≤ n ^ (0.133 : ℝ) := by
  have hn := zero_lt_one.trans_le h.n_one
  have hl := zero_lt_one.trans_le h.L_one
  have pos (j : ℕ) : 0 < (K n (j+1) : ℝ)^4 * (C * (log n)^2) :=
    mul_pos (pow_pos (K_pos h _) _) (by positivity)
  have pc : 0 < cost n C m :=
    mul_pos (mul_pos (pow_pos (K_pos h _) _) (by positivity)) (prod_pos (fun j _ => pos j))
  rw [← log_le_log_iff pc (rpow_pos_of_pos hn _), cost_formula h hc, log_rpow hn]
  have extra := mul_le_mul_of_nonneg_left h.charge
    (show (0:ℝ) ≤ m+1 by positivity)
  have hms := mul_le_mul_of_nonneg_right (steps h hk a) (log_nonneg h.L_one)
  have sq : log (log n) ≤ log (log n)^2 := by nlinarith only [h.E_three]
  linarith only [initial h, sum_levels h hk a, extra, hms, sq, h.absorb,h.L_one]

/-- For every fixed positive overhead C all sufficiently large degrees
have a terminating sequence with the claimed bound on the product. -/
theorem eventually_supply (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ k₀ : ℕ, (log n)^2 ≤ k₀ →
      ∃ m, Active n k₀ m ∧ accuracy (log n) (K n m) ≤ k₀ ∧
        (m:ℝ) ≤ 2 * log (log n) ∧ cost n C m ≤ (n:ℝ)^(0.133 : ℝ) := by
  filter_upwards [eventually_room C] with n h
  intro k₀ hk
  obtain ⟨m,a,last,len⟩ := stops h hk
  exact ⟨m,a,last,len,cost_bound h hc hk a⟩




/-- The radius at index m+1 supplies the opening law. Each descending
index consumes one conversion, except index zero which only routes. -/
theorem chain_cost (hc : 0 < C) {R : ℕ → ℝ}
    (final : R 0 ≤ ((K n 0 : ℝ)^3 * (C * (log n)^2)) * R 1)
    (convert : ∀ j < m, R (j+1) ≤ ((K n (j+1) : ℝ)^4 * (C * (log n)^2)) * R (j+2)) :
    R 0 ≤ cost n C m * R (m+1) := by
  induction m with
  | zero => simpa [cost] using final
  | succ m ih =>
    have p : 0 ≤ cost n C m := by
      unfold cost
      exact mul_nonneg (by positivity) (prod_nonneg (fun _ _ => by positivity))
    have step : cost n C (m+1) =
        cost n C m * ((K n (m+1) : ℝ)^4 * (C * (log n)^2)) := by
      unfold cost
      rw [prod_range_succ]
      simp only [mul_assoc]
    rw [step,mul_assoc]
    exact (ih (fun j hj => convert j (by omega))).trans
      (mul_le_mul_of_nonneg_left (convert m (by omega)) p)

theorem radius_bound (h : Room n C) (hc : 0 < C) (hk : (log n)^2 ≤ k₀)
    (a : Active n k₀ m) {R : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (start : R (m+1) ≤ r)
    (final : R 0 ≤ ((K n 0 : ℝ)^3 * (C * (log n)^2)) * R 1)
    (convert : ∀ j < m, R (j+1) ≤ ((K n (j+1) : ℝ)^4 * (C * (log n)^2)) * R (j+2)) :
    R 0 ≤ r * n^(0.133:ℝ) := by
  have p : 0 ≤ cost n C m := by
    unfold cost
    exact mul_nonneg (by positivity) (prod_nonneg (fun _ _ => by positivity))
  apply (chain_cost hc final convert).trans
  apply (mul_le_mul_of_nonneg_left start p).trans
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_right (cost_bound h hc hk a) hr

/-- The arithmetic after applying the volume implication at line 1044. -/
theorem diameter_bound {r D R : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r)
    (price : R ≤ r * n^(0.133:ℝ)) (volume : D ≤ R * n^(4.006:ℝ)) :
    D ≤ r * n^(4.15:ℝ) := by
  have hn' := zero_lt_one.trans_le hn
  apply volume.trans
  apply (mul_le_mul_of_nonneg_right price (rpow_pos_of_pos hn' _).le).trans
  rw [mul_assoc,← rpow_add hn']
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn (by norm_num)) hr

end Six.NestSupply
