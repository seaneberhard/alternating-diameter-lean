import Six.CycleRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! The original and enlarged fixed-letter thresholds in paper.tex, lines 182 and 3244. -/

open Finset Equiv

namespace Six.CycleRootThreshold

/-- Rounding the number of marks upwards and the separation cut-off downwards
preserves the strict gap used by the incidence estimate. -/
theorem gap {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ≤ 808 / 1000) :
    n * ⌊(n : ℝ) ^ r⌋₊ < ⌈2 * (n : ℝ) ^ (95 / 100 : ℝ)⌉₊ ^ 2 := by
  have ho : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le ho
  have hmark := Real.rpow_pos_of_pos hp (95 / 100)
  have hlt : (n : ℝ) * ⌊(n : ℝ) ^ r⌋₊ < (⌈2 * (n : ℝ) ^ (95 / 100 : ℝ)⌉₊ : ℝ) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * (n : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_pos_of_pos hp _).le) hp.le
      _ = (n : ℝ) ^ (r + 1) := by rw [Real.rpow_add_one hp.ne', mul_comm]
      _ ≤ (n : ℝ) ^ ((95 / 100 : ℝ) * ((2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ho (by norm_num; linarith)
      _ = ((n : ℝ) ^ (95 / 100 : ℝ)) ^ 2 := Real.rpow_mul_natCast hp.le _ _
      _ < _ := pow_lt_pow_left₀ (lt_of_lt_of_le (by linarith only [hmark] :
        (n : ℝ) ^ (95 / 100 : ℝ) < 2 * (n : ℝ) ^ (95 / 100 : ℝ)) (Nat.le_ceil _))
        hmark.le (by decide)
  exact_mod_cast hlt

theorem few_roots_real {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Perm α)) (w : Perm α) (p : ℕ) (hn : 1 ≤ Fintype.card α)
    {r : ℝ} (hr : r ≤ 808 / 1000) (hpow : ∀ v ∈ S, v ^ p = w)
    (hmark : ∀ v ∈ S, 2 * (Fintype.card α : ℝ) ^ (95 / 100 : ℝ) ≤
      (CycleRoots.mark v p).card)
    (hsep : ∀ v ∈ S, ∀ u ∈ S, v ≠ u →
      ((univ.filter (fun x => v x = u x)).card : ℝ) ≤ (Fintype.card α : ℝ) ^ r) :
    S.card ≤ (Fintype.card α) ^ 2 :=
  CycleRoots.few_roots S w p _ _ (gap hn hr) hpow
    (fun v hv => Nat.ceil_le.mpr (hmark v hv))
    (fun v hv u hu hne => Nat.le_floor (hsep v hv u hu hne))

end Six.CycleRootThreshold
