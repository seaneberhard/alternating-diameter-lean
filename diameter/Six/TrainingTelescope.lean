import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The more economical radii in lines 1477–1498 give a five-step estimate.
Adapted from MomentTelescope. The charge at index zero is still E m − U.
-/

noncomputable section
open Finset
namespace Six.TrainingTelescope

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
  direct : ∀ i, T*d ≤ i → i < N+T*d → C i ≤ E (i+5) - E i + B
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
    g.tail m (T*d) ≤ 5 * (g.E (N+T*d+5) - U) := by
  let a := T*d
  let F := fun i => g.E (a+i) + g.E (a+i+1) + g.E (a+i+2) + g.E (a+i+3) + g.E (a+i+4)
  have step : ∀ i ∈ range m, g.C (a+i) - g.B ≤ F (i+1) - F i := by
    intro i hi
    have hi' := mem_range.mp hi
    change g.C (a+i) - g.B ≤
      (g.E (a+i+1) + g.E (a+i+2) + g.E (a+i+3) + g.E (a+i+4) + g.E (a+i+5)) -
      (g.E (a+i) + g.E (a+i+1) + g.E (a+i+2) + g.E (a+i+3) + g.E (a+i+4))
    linarith only [g.direct (a+i) (by omega) (by omega)]
  have h := sum_le_sum step
  rw [sum_range_sub F] at h
  have lo (i : ℕ) : U ≤ g.E i :=
    g.init.trans ((g.finish 0 (Nat.zero_le _)).trans (g.mono (Nat.zero_le _)))
  have hi (i : ℕ) (h : i ≤ N+T*d+5) : g.E i ≤ g.E (N+T*d+5) := g.mono h
  change g.tail m a ≤ _
  change g.tail m a ≤
    (g.E (a+m) + g.E (a+m+1) + g.E (a+m+2) + g.E (a+m+3) + g.E (a+m+4)) -
    (g.E a + g.E (a+1) + g.E (a+2) + g.E (a+3) + g.E (a+4)) at h
  linarith only [h, lo a, lo (a+1), lo (a+2), lo (a+3), lo (a+4),
    hi (a+m) (by omega), hi (a+m+1) (by omega), hi (a+m+2) (by omega),
    hi (a+m+3) (by omega), hi (a+m+4) (by omega)]

/-- The two remaining centraliser sums cost five final volume increments
each. The uncancelled endpoint costs one more. -/
theorem telescope :
    ((N:ℝ)+d) * (D - (g.A+g.B)) ≤
      (∑ j ∈ range (T+1), (1/2:ℝ)^j * (g.E (N+j*d) - U)) +
        11 * (1/2:ℝ)^T * (g.E (N+T*d+5) - U) := by
  have last : g.charge (T*d) ≤ 11 * (g.E (N+T*d+5) - U) := by
    have hd := g.small
    unfold charge
    linarith only [g.last_tail N le_rfl, g.last_tail d hd,
      g.mono (show T*d+d ≤ N+T*d+5 by omega)]
  refine (g.iterate T le_rfl).trans (add_le_add le_rfl ?_)
  rw [mul_right_comm (11:ℝ), mul_comm (_ * _) ((1/2:ℝ)^T)]
  exact mul_le_mul_of_nonneg_left last (by positivity)

end Growth
end Six.TrainingTelescope
