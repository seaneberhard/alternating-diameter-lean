import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Logarithmic gain from the tuple recursion

The recurrence in lines 2751–2756 of the paper starts at power `d`.  The sum
in lines 2772–2778 is a lower bound for the logarithmic gain, after scaling
by the parameter β.  Rounding each tuple size upwards preserves the bound.
-/

namespace Six.BlockHarm

open Finset

noncomputable def gain (d M : ℕ) (B : ℝ) : ℝ :=
  ∑ i ∈ Ioc d M, (1 / (i : ℝ) - B / (2 * (i : ℝ) ^ 2))

theorem gain_succ {d i : ℕ} (hdi : d ≤ i) (B : ℝ) :
    gain d (i + 1) B = gain d i B +
      (1 / ((i : ℝ) + 1) - B / (2 * ((i : ℝ) + 1) ^ 2)) := by
  unfold gain
  rw [sum_Ioc_succ_top hdi, Nat.cast_succ]

/-- The quadratic logarithm estimate of Shared/LinearAlgebra/Estimates.lean,
deduced directly from Mathlib's rational lower bound. -/
theorem log_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hx)
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_nonneg hx 3]

theorem step_gain {B β r : ℝ} (hb : 0 ≤ β) (hbB : β ≤ B) (hr : 0 < r) :
    β * (1 / r - B / (2 * r ^ 2)) ≤ Real.log (1 + β / r) := by
  refine le_trans ?_ (log_lower (div_nonneg hb hr.le))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hbB hb]

theorem block_growth {d M : ℕ} {B β : ℝ} {t : ℕ → ℝ}
    (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B) (ht : 0 < t d)
    (hstep : ∀ i, d ≤ i → i < M → (1 + β / ((i : ℝ) + 1)) * t i ≤ t (i + 1)) :
    β * gain d M B ≤ Real.log (t M) - Real.log (t d) := by
  suffices ∀ k, d ≤ k → k ≤ M → 0 < t k ∧
      β * gain d k B ≤ Real.log (t k) - Real.log (t d) from
    (this M hdM le_rfl).2
  intro k hdk
  induction hdk with
  | refl =>
    intro _
    exact ⟨ht, by simp [gain]⟩
  | @step i hdi ih =>
    intro hi
    obtain ⟨hip, hig⟩ := ih ((Nat.le_succ i).trans hi)
    have hp : 0 < 1 + β / ((i : ℝ) + 1) := by positivity
    have hnext := hstep i hdi hi
    refine ⟨lt_of_lt_of_le (mul_pos hp hip) hnext, ?_⟩
    have hlog := Real.log_le_log (mul_pos hp hip) hnext
    rw [Real.log_mul hp.ne' hip.ne'] at hlog
    rw [gain_succ hdi, mul_add]
    linarith only [hig, hlog, step_gain hb hbB (show 0 < (i : ℝ) + 1 by positivity)]

theorem block_growth_ceil {d M : ℕ} {B β : ℝ} {t : ℕ → ℕ}
    (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B) (ht : 0 < t d)
    (hstep : ∀ i, d ≤ i → i < M →
      t (i + 1) = ⌈(1 + β / ((i : ℝ) + 1)) * (t i : ℝ)⌉₊) :
    β * gain d M B ≤ Real.log (t M) - Real.log (t d) := by
  apply block_growth (t := fun i => (t i : ℝ)) hdM hb hbB (Nat.cast_pos.mpr ht)
  intro i hdi hi
  rw [hstep i hdi hi]
  exact Nat.le_ceil _

end Six.BlockHarm
