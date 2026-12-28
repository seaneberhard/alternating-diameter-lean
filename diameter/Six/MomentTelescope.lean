import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The list bound in paper.tex, lines 670–714. The initial stabiliser estimate
charges E m − U at the unshifted index (line 693), correcting the j = 0 term
in line 697 from E m − E 0 to E m − U. This is important since
E 0 is the log volume at radius 3r and can exceed U. Pairing the two sums
before iterating makes the cancellation at every later index explicit.
-/

noncomputable section
open Finset
namespace Six.MomentTelescope

/-- The three counting estimates required through the last relevant index.
Here D is the log number of peak images and U is the starting log volume. -/
structure Growth (N d T : ℕ) (U D : ℝ) where
  E : ℕ → ℝ
  H : ℕ → ℝ
  C : ℕ → ℝ
  A : ℝ
  B : ℝ
  O : ℝ
  small : d ≤ N
  init : U ≤ H 0 + O
  finish : ∀ i, i ≤ N → H i + O ≤ E i
  stab : ∀ i, i < N → H i + D ≤ H (i+1) + C i + A
  shift : ∀ i, i+d < N+T*d → 2*C i ≤ C (i+d) + E (i+d+1) - E (i+d) + B
  direct : ∀ i, T*d ≤ i → i < N+T*d → C i ≤ E (i+3) - E i + B
  mono : Monotone E

variable {N d T : ℕ} {U D : ℝ}

namespace Growth

variable (g : Growth N d T U D)

private def tail (m a : ℕ) := ∑ i ∈ range m, (g.C (a+i) - g.B)

private def charge (a : ℕ) :=
  g.E (a+d) - U + g.tail N a + g.tail d a

private theorem initial (m : ℕ) (hm : m ≤ N) :
    m * (D - (g.A+g.B)) ≤ g.E m - U + g.tail m 0 := by
  have step : ∀ i ∈ range m, D - (g.A+g.B) ≤
      (g.H (i+1) - g.H i) + (g.C (0+i) - g.B) := by
    intro i hi
    rw [zero_add]
    linarith only [g.stab i ((mem_range.mp hi).trans_le hm)]
  have h := sum_le_sum step
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_range_sub g.H] at h
  unfold tail
  linarith only [h, g.init, g.finish m hm]

private theorem shift_sum (m a : ℕ) (hm : m ≤ N) (ha : a+d ≤ T*d) :
    2 * g.tail m a ≤ g.tail m (a+d) + (g.E (a+d+m) - g.E (a+d)) := by
  let F := fun i => g.E (a+d+i)
  have step : ∀ i ∈ range m, 2 * (g.C (a+i) - g.B) ≤
      (g.C (a+d+i) - g.B) + (F (i+1) - F i) := by
    intro i hi
    have hi' := mem_range.mp hi
    unfold F
    rw [← Nat.add_assoc, show a+d+i = a+i+d by omega]
    linarith only [g.shift (a+i) (by omega)]
  have h := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, sum_range_sub F] at h
  exact h

private theorem advance (a : ℕ) (ha : a+d ≤ T*d) :
    2 * g.charge a ≤ g.E (N+(a+d)) - U + g.charge (a+d) := by
  unfold charge
  rw [Nat.add_comm N (a+d)]
  linarith only [g.shift_sum N a le_rfl ha, g.shift_sum d a g.small ha]

private theorem iterate (t : ℕ) (ht : t ≤ T) :
    ((N:ℝ)+d) * (D - (g.A+g.B)) ≤
      (∑ j ∈ range (t+1), (1/2:ℝ)^j * (g.E (N+j*d) - U)) +
        (1/2:ℝ)^t * g.charge (t*d) := by
  induction t with
  | zero =>
      simp only [zero_add, sum_range_one, pow_zero, zero_mul, Nat.add_zero, one_mul, charge]
      linarith only [g.initial N le_rfl, g.initial d g.small]
  | succ t ih =>
      have ha : t*d+d ≤ T*d := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ ht
      have h := mul_le_mul_of_nonneg_left (g.advance (t*d) ha)
        (by positivity : 0 ≤ (1/2:ℝ)^t)
      rw [sum_range_succ, pow_succ, Nat.succ_mul]
      linarith only [ih (by omega), h]

private theorem last_tail (m : ℕ) (hm : m ≤ N) :
    g.tail m (T*d) ≤ 3 * (g.E (N+T*d+3) - U) := by
  let a := T*d
  let F := fun i => g.E (a+i) + g.E (a+i+1) + g.E (a+i+2)
  have step : ∀ i ∈ range m, g.C (a+i) - g.B ≤ F (i+1) - F i := by
    intro i hi
    have hi' := mem_range.mp hi
    change g.C (a+i) - g.B ≤
      (g.E (a+i+1) + g.E (a+i+2) + g.E (a+i+3)) -
      (g.E (a+i) + g.E (a+i+1) + g.E (a+i+2))
    linarith only [g.direct (a+i) (by omega) (by omega)]
  have h := sum_le_sum step
  rw [sum_range_sub F] at h
  have lo (i : ℕ) : U ≤ g.E i :=
    g.init.trans ((g.finish 0 (Nat.zero_le _)).trans (g.mono (Nat.zero_le _)))
  have hi (i : ℕ) (h : i ≤ N+T*d+3) : g.E i ≤ g.E (N+T*d+3) := g.mono h
  change g.tail m a ≤ _
  change g.tail m a ≤
    (g.E (a+m) + g.E (a+m+1) + g.E (a+m+2)) -
    (g.E a + g.E (a+1) + g.E (a+2)) at h
  linarith only [h, lo a, lo (a+1), lo (a+2),
    hi (a+m) (by omega), hi (a+m+1) (by omega), hi (a+m+2) (by omega)]

/-- The two remaining centraliser sums cost three final volume increments
each. The uncancelled endpoint costs one more. -/
theorem telescope :
    ((N:ℝ)+d) * (D - (g.A+g.B)) ≤
      (∑ j ∈ range (T+1), (1/2:ℝ)^j * (g.E (N+j*d) - U)) +
        7 * (1/2:ℝ)^T * (g.E (N+T*d+3) - U) := by
  have last : g.charge (T*d) ≤ 7 * (g.E (N+T*d+3) - U) := by
    have hd := g.small
    unfold charge
    linarith only [g.last_tail N le_rfl, g.last_tail d hd,
      g.mono (show T*d+d ≤ N+T*d+3 by omega)]
  refine (g.iterate T le_rfl).trans (add_le_add le_rfl ?_)
  rw [mul_right_comm (7:ℝ), mul_comm (_ * _) ((1/2:ℝ)^T)]
  exact mul_le_mul_of_nonneg_left last (by positivity)

/-- The usable growth envelope in (better), raised to the 75th power,
together with the two logarithmic lifting costs. -/
structure Budget (l b : ℝ) : Prop where
  start : 0 < U
  scale : 0 ≤ l
  level : 0 < b
  fee : g.A + g.B ≤ U / 1000000
  bound : ∀ i, N ≤ i → i ≤ N+T*d+3 → (g.E i / U)^75 * b^39 ≤ 4.01 * l^i

/-- A geometric majorant for the list sum. Three comparisons of 75th
powers suffice, one each for the initial term, step ratio and endpoint. -/
theorem listBound {l b x y z ξ : ℝ} (h : g.Budget l b)
    (hn : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hne : y/2 ≠ 1)
    (hinit : 4.01 * l^N ≤ x^75 * b^39)
    (hstep : l^d ≤ y^75)
    (hend : 4.01 * l^(N+T*d+3) ≤ z^75 * b^39)
    (hcalc : x * (((y/2)^(T+1)-1)/(y/2-1)) - (((1/2)^(T+1)-1)/(1/2-1)) +
      7 * (1/2)^T * (z-1) ≤ ((N:ℝ)+d) * (ξ - 1/1000000)) :
    D ≤ ξ * U := by
  have hp : 0 < (N:ℝ) + d := by positivity
  have envelope (i : ℕ) (hi : N ≤ i) (hi' : i ≤ N+T*d+3)
      (w : ℝ) (hw : 0 ≤ w) (cost : 4.01 * l^i ≤ w^75 * b^39) :
      g.E i - U ≤ (w-1) * U := by
    have u : g.E i / U ≤ w := le_of_pow_le_pow_left₀ (by decide : 75 ≠ 0) hw
      (le_of_mul_le_mul_right ((h.bound i hi hi').trans cost) (pow_pos h.level 39))
    linarith only [(div_le_iff₀ h.start).mp u]
  have term : ∀ j ∈ range (T+1), (1/2:ℝ)^j * (g.E (N+j*d) - U) ≤
      (x * (y/2)^j - (1/2)^j) * U := by
    intro j hj
    have hj' : j*d ≤ T*d := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hj))
    have cost : 4.01 * l^(N+j*d) ≤ (x*y^j)^75 * b^39 := by
      have hl := h.scale
      rw [pow_add, Nat.mul_comm j d, pow_mul, ← mul_assoc]
      refine (mul_le_mul hinit (pow_le_pow_left₀ (by positivity) hstep j)
        (by positivity) (mul_nonneg (by positivity) (pow_nonneg h.level.le 39))).trans_eq ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 75 j]
      ring
    have h' := envelope (N+j*d) (by omega) (by omega) _ (by positivity) cost
    refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (1/2:ℝ)^j)).trans_eq ?_
    rw [show y/2 = y * (1/2) by ring, mul_pow]
    ring
  have hs := sum_le_sum term
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, geom_sum_eq hne,
    geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)] at hs
  have he := mul_le_mul_of_nonneg_left
    (envelope _ (by omega) le_rfl z hz hend) (by positivity : 0 ≤ 7 * (1/2:ℝ)^T)
  have main := g.telescope.trans (add_le_add hs he)
  apply le_of_mul_le_mul_left _ hp
  linarith only [main, mul_le_mul_of_nonneg_right hcalc h.start.le,
    mul_le_mul_of_nonneg_left h.fee hp.le]

/-- Step I, with t an upper bound on b^(-39/75), where b denotes the
corrected multiplier B in the paper. -/
theorem listI (g : Growth 15 8 20 U D) {b t : ℝ} (h : g.Budget 2.015 b)
    (ht : 1/2 ≤ t) (hb : 1 ≤ t^75 * b^39) :
    D ≤ (0.11049*t - 2/23) * U := by
  have ht' : 0 ≤ t := by linarith only [ht]
  refine g.listBound (x := 1.171917219*t) (y := 1.077596087) (z := 5.372643757*t)
    h (by decide) (by positivity) (by norm_num) (by positivity) (by norm_num) ?_
    (by norm_num) ?_ ?_
  · rw [mul_pow, mul_assoc]
    refine le_trans (b := (1.171917219:ℝ)^75 * 1) (by norm_num) ?_
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · rw [mul_pow, mul_assoc]
    refine le_trans (b := (5.372643757:ℝ)^75 * 1) (by norm_num) ?_
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · norm_num
    linarith only [ht]

theorem listII (g : Growth 14 5 20 U D) (h : g.Budget 2.099 1.17999) :
    D ≤ 0.01377 * U := by
  refine g.listBound (x := 1.073431125) (y := 1.050672816) (z := 2.971697503) h
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem listIII (g : Growth 10 5 20 U D) (h : g.Budget 2.099 1.17999) :
    D ≤ 0.01159 * U := by
  refine g.listBound (x := 1.031811080) (y := 1.050672816) (z := 2.856476152) h
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem listIV (g : Growth 8 3 20 U D) (h : g.Budget 2.321 1.21399) :
    D ≤ 0.00787 * U := by
  refine g.listBound (x := 1.007524038) (y := 1.034253516) (z := 2.043725362) h
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- The first use of step I pays for the exact second block, lines 710–714. -/
theorem first_volume (g : Growth 15 8 20 U D) (h : g.Budget 2.015 0.99999)
    {kL : ℝ} (peak : 0.498 * kL ≤ D) : 21 * kL ≤ U := by
  have h' := g.listI (t := 1.00001) h (by norm_num) (by norm_num)
  linarith only [h', h.start, peak]

end Growth
end Six.MomentTelescope
