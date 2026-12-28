import Six.WalkEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The inverse-list argument of paper.tex, lines 1815–1835.
The joint law records the starting tuple and the current tuple. We use
a coding inequality for this law, without conditioning on entire paths. -/

noncomputable section
namespace Six.WalkList

open Finset Real Six.WalkEntropy

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Joint law after one independent step. -/
def step (J : α → β → ℝ) (K : β → β → ℝ) (x : α) (y : β) : ℝ :=
  ∑ v, J x v * K v y

/-- Marginal law of the current tuple. -/
def marginal (J : α → β → ℝ) (v : β) : ℝ := ∑ x, J x v

/-- The probability that the starting tuple occurs in the inverse list. -/
def success [DecidableEq α] (J : α → β → ℝ) (L : β → Finset α) : ℝ :=
  ∑ x, ∑ y, if x ∈ L y then J x y else 0

/-- The logarithmic gain when the inverse list can be used. -/
def gain [DecidableEq α] (L : β → Finset α) (D : ℝ) (x : α) (y : β) : ℝ :=
  if x ∈ L y then log (Fintype.card α) - D else 0

private theorem row_code {k q d : β → ℝ} (hk : ∀ y, 0 ≤ k y)
    (hk1 : ∑ y, k y = 1) (hq : ∀ y, 0 ≤ q y) (hs : ∀ y, 0 < k y → 0 < q y) :
    H k + (∑ y, k y * (d y + log (q y))) ≤
      log 2 + (∑ y, q y * exp (d y)) / 2 - 1 := by
  have hpt (y : β) :
      -(k y * log (k y)) + k y * (d y + log (q y)) ≤
      k y * log 2 + q y * exp (d y) / 2 - k y := by
    rcases (hk y).eq_or_lt with hz | h
    · simpa [← hz] using div_nonneg (mul_nonneg (hq y) (exp_pos (d y)).le)
        (show (0:ℝ) ≤ 2 by norm_num)
    have hq' := hs y h
    have ht := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos
        (div_pos (mul_pos hq' (exp_pos (d y))) (by norm_num : (0:ℝ) < 2)) h)) h.le
    rw [Real.log_div (by positivity) h.ne', Real.log_div (by positivity) (by norm_num),
        Real.log_mul hq'.ne' (exp_pos _).ne', log_exp,
        mul_sub (k y) (_ / _) 1, mul_div_cancel₀ _ h.ne'] at ht
    linarith
  have h := sum_le_sum (s := univ) (fun y _ => hpt y)
  rw [sum_add_distrib, sum_neg_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    hk1, one_mul] at h
  simpa only [div_eq_mul_inv, ← Finset.sum_mul, H] using h

variable {J : α → β → ℝ} {K : β → β → ℝ}

omit [Fintype α] in
theorem step_nonneg (hJ : ∀ x v, 0 ≤ J x v) (hK : ∀ v y, 0 ≤ K v y) (x : α) (y : β) :
    0 ≤ step J K x y :=
  sum_nonneg fun v _ => mul_nonneg (hJ x v) (hK v y)

omit [Fintype α] in
theorem step_row (hK1 : ∀ v, ∑ y, K v y = 1) (x : α) :
    ∑ y, step J K x y = ∑ v, J x v := by
  unfold step
  rw [sum_comm]
  simp [← Finset.mul_sum, hK1]

theorem marginal_sum [Nonempty α] (hJ1 : ∀ x, ∑ v, J x v = (Fintype.card α : ℝ)⁻¹) :
    ∑ v, marginal J v = 1 := by
  unfold marginal
  rw [sum_comm]
  simp [hJ1, (Nat.cast_pos.mpr (Fintype.card_pos (α := α)) : (0:ℝ) < _).ne']

omit [Fintype β] in
theorem marginal_nonneg (hJ : ∀ x v, 0 ≤ J x v) (v : β) : 0 ≤ marginal J v :=
  sum_nonneg fun x _ => hJ x v

private theorem weighted_code (hJ : ∀ x v, 0 ≤ J x v) (hK : ∀ v y, 0 ≤ K v y)
    (hK1 : ∀ v, ∑ y, K v y = 1) (d : α → β → ℝ) (x : α) :
    let q := marginal (step J K)
    (∑ v, J x v * H (K v)) + (∑ y, step J K x y * (d x y + log (q y))) ≤
      (∑ v, J x v) * (log 2 + (∑ y, q y * exp (d x y)) / 2 - 1) := by
  intro q
  have hpt (v : β) :
      J x v * H (K v) + (∑ y, J x v * K v y * (d x y + log (q y))) ≤
      J x v * (log 2 + (∑ y, q y * exp (d x y)) / 2 - 1) := by
    rcases (hJ x v).eq_or_lt with hz | hv
    · simp [← hz]
    have hs (y : β) (hy : 0 < K v y) : 0 < q y := by
      have h1 : J x v * K v y ≤ step J K x y :=
        single_le_sum (f := fun v => J x v * K v y)
          (fun v _ => mul_nonneg (hJ x v) (hK v y)) (mem_univ v)
      have h2 : step J K x y ≤ q y :=
        single_le_sum (f := fun x => step J K x y)
          (fun x _ => step_nonneg hJ hK x y) (mem_univ x)
      exact (mul_pos hv hy).trans_le (h1.trans h2)
    have hh := mul_le_mul_of_nonneg_left
      (row_code (d := d x) (hK v) (hK1 v) (marginal_nonneg (step_nonneg hJ hK)) hs) hv.le
    rw [mul_add (J x v) (H _), Finset.mul_sum] at hh
    simpa only [mul_assoc] using hh
  have h := sum_le_sum (s := univ) (fun v _ => hpt v)
  rw [sum_add_distrib, sum_comm (f := fun v y => J x v * K v y * _), ← sum_mul] at h
  simp only [step, sum_mul]
  simpa only [sum_mul] using h

variable [Nonempty α] [DecidableEq α] {L : β → Finset α} {D : ℝ}

omit [Fintype β] in
private theorem gain_bound (hL : ∀ y, ((L y).card : ℝ) ≤ exp D) (y : β) :
    ∑ x, exp (gain L D x y) ≤ 2 * Fintype.card α := by
  let m := (Fintype.card α : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hm' : exp (log m - D) = m / exp D := by rw [exp_sub, exp_log hm]
  have hi : (L y).card * (m / exp D) ≤ m := by
    calc
      _ ≤ exp D * (m / exp D) := mul_le_mul_of_nonneg_right (hL y) (by positivity)
      _ = m := mul_div_cancel₀ _ (exp_pos _).ne'
  calc
    _ ≤ ∑ x, (1 + if x ∈ L y then m / exp D else 0) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases h : x ∈ L y
      · simp only [gain, ite_eq_left h]
        change exp (log m - D) ≤ 1 + m / exp D
        rw [hm']; linarith
      · simp [gain, h]
    _ = m + (L y).card * (m / exp D) := by
      rw [sum_add_distrib, ← sum_filter]
      simp [m]
    _ ≤ 2 * Fintype.card α := by change _ ≤ 2 * m; linarith

private theorem code_budget (hL : ∀ y, ((L y).card : ℝ) ≤ exp D)
    {q : β → ℝ} (hq : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) :
    (∑ x, (Fintype.card α : ℝ)⁻¹ *
      (log 2 + (∑ y, q y * exp (gain L D x y)) / 2 - 1)) ≤ log 2 := by
  let m := (Fintype.card α : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have h : (∑ x, ∑ y, q y * exp (gain L D x y)) ≤ 2 * m := by
    rw [sum_comm]
    calc
      _ ≤ ∑ y, q y * (2 * m) := by
        refine sum_le_sum fun y _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (gain_bound hL y) (hq y)
      _ = 2 * m := by rw [← sum_mul, hq1, one_mul]
  rw [← Finset.mul_sum, inv_mul_le_iff₀ hm, sum_sub_distrib, sum_add_distrib]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_one]
  dsimp [m] at *
  linarith


omit [Nonempty α] in
private theorem gain_sum (J : α → β → ℝ) (L : β → Finset α) (D : ℝ) :
    (∑ x, ∑ y, J x y * (gain L D x y + log (marginal J y))) =
      success J L * (log (Fintype.card α) - D) - H (marginal J) := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [sum_comm (f := fun x y => J x y * log (marginal J y))]
  simp only [success, H, sub_neg_eq_add, marginal, Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x ∈ L y <;> simp [h, gain]

/-- One step of the entropy recursion. The only walk-specific input is the
sum of row collision probabilities. This is the trace in line 1805. -/
theorem entropy_step (hJ : ∀ x v, 0 ≤ J x v)
    (hJ1 : ∀ x, ∑ v, J x v = (Fintype.card α : ℝ)⁻¹) (hK : ∀ v y, 0 ≤ K v y)
    (hK1 : ∀ v, ∑ y, K v y = 1) (htrace : ∑ v, collision (K v) ≤ 3/2)
    (hL : ∀ y, ((L y).card : ℝ) ≤ exp D) :
    H (marginal J) + success (step J K) L * (log (Fintype.card α) - D) - log 3 ≤
      H (marginal (step J K)) := by
  have bind := sum_le_sum (s := univ) (fun x _ => weighted_code hJ hK hK1 (gain L D) x)
  simp only [hJ1] at bind
  have hb := bind.trans (code_budget hL (marginal_nonneg (step_nonneg hJ hK))
    (marginal_sum (fun x => (step_row hK1 x).trans (hJ1 x))))
  rw [sum_add_distrib, sum_comm (f := fun x v => J x v * H (K v)),
    gain_sum] at hb
  have hw := weighted_row_bound (marginal_nonneg hJ) (marginal_sum hJ1) hK hK1
    (by norm_num) htrace
  have hl : log 3 = log (3/2) + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  simp only [← Finset.sum_mul] at hb
  unfold marginal at hw
  unfold marginal at hb ⊢
  linarith only [hw, hl, hb]

/-- The entropy of a law on a finite space is at most its log-cardinality. -/
theorem entropy_upper [Nonempty β] {q : β → ℝ} (hq : ∀ y, 0 ≤ q y) (h1 : ∑ y, q y = 1) :
    H q ≤ log (Fintype.card β) := by
  have hc : 0 < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh := gibbs_bound (q := fun _ => 1) hq h1 (fun _ => by norm_num)
    (fun _ _ => by norm_num) hc (by simp)
  simpa [sub_nonpos] using hh

/-- Accumulate the entropy increment for any number of draws, including
the 36 draws in the final blocks (paper.tex lines 2824–2829). -/
theorem iterate [Nonempty β] (P : ℕ → α → β → ℝ)
    (hP : ∀ m x v, 0 ≤ P m x v) (hP1 : ∀ m x, ∑ v, P m x v = (Fintype.card α : ℝ)⁻¹)
    (h0 : log (Fintype.card α) ≤ H (marginal (P 0)))
    (hstep : ∀ m, P (m+1) = step (P m) K)
    (hK : ∀ v y, 0 ≤ K v y) (hK1 : ∀ v, ∑ y, K v y = 1)
    (htrace : ∑ v, collision (K v) ≤ 3/2)
    (hL : ∀ y, ((L y).card : ℝ) ≤ exp D)
    {r : ℕ} {a : ℝ} (hs : ∀ m : ℕ, m < r → 1 - ((m:ℝ)+1)*a ≤ success (P (m+1)) L)
    (hlt : 0 ≤ log (Fintype.card α) - D) :
    log (Fintype.card α) + ((r:ℝ) - r*(r+1:ℝ)*a/2) * (log (Fintype.card α) - D) -
      r * log 3 ≤ log (Fintype.card β) := by
  have cum (m : ℕ) (hm : m ≤ r) :
      log (Fintype.card α) + ((m:ℝ) - m*(m+1:ℝ)*a/2) * (log (Fintype.card α) - D) -
        m * log 3 ≤ H (marginal (P m)) := by
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      have hnext := entropy_step (hP m) (hP1 m) hK hK1 htrace hL
      rw [← hstep m] at hnext
      have hmass := mul_le_mul_of_nonneg_right (hs m hm) hlt
      push_cast
      linarith only [hprev,hnext,hmass]
  have hfinal := (cum r (le_refl _)).trans
    (entropy_upper (marginal_nonneg (hP r)) (marginal_sum (hP1 r)))
  exact hfinal

/-- The twenty-step estimate (paper.tex lines 1825–1835). The input and
output sizes may be any finite sizes subject to the given numerical slack. -/
theorem list_bound [Nonempty β] (P : ℕ → α → β → ℝ)
    (hP : ∀ m x v, 0 ≤ P m x v) (hP1 : ∀ m x, ∑ v, P m x v = (Fintype.card α : ℝ)⁻¹)
    (h0 : log (Fintype.card α) ≤ H (marginal (P 0)))
    (hstep : ∀ m, P (m+1) = step (P m) K)
    (hK : ∀ v y, 0 ≤ K v y) (hK1 : ∀ v, ∑ y, K v y = 1)
    (htrace : ∑ v, collision (K v) ≤ 3/2)
    (hL : ∀ y, ((L y).card : ℝ) ≤ exp D)
    (hs : ∀ m : ℕ, m < 20 → 1 - ((m:ℝ)+1)/20 ≤ success (P (m+1)) L)
    {A : ℝ} (ha : log (Fintype.card β) ≤ A)
    (hb : 4999/10000 * A ≤ log (Fintype.card α)) (hc : 20 * log 3 ≤ 1/1000 * A) :
    0.447 * A ≤ D := by
  have hA := (Real.log_nonneg (show 1 ≤ (Fintype.card β : ℝ) by
    exact_mod_cast Fintype.card_pos (α := β))).trans ha
  by_cases hd : log (Fintype.card α) ≤ D
  · linarith
  have hlt := sub_nonneg.mpr (not_le.mp hd).le
  have hfinal := iterate P hP hP1 h0 hstep hK hK1 htrace hL (r := 20) (a := 1/20)
    (by intro m hm; simpa only [div_eq_mul_inv, one_mul] using hs m hm) hlt
  norm_num at hfinal
  linarith

end Six.WalkList
