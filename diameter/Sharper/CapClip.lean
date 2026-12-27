import CapBase
import JoinBounds

namespace Diameter250.Faster.Independent.CapClip
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.CapBase

/-- Clipping at one coordinate costs precisely the mean excess of its line averages. -/
theorem clip_bounds {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    {D : ℝ} (hD : 0 < D) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z) (d : P) :
    (∀ z, 0 ≤ clip D J d z) ∧
    (∀ z, clip D J d z ≤ J z) ∧
    (∀ z, line (clip D J d) d z ≤ D) ∧
    (unif (Input P n)).ex J = (unif (Input P n)).ex (clip D J d) +
      (unif (Input P n)).ex (fun z => max 0 (line J d z - D)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    unfold clip
    exact mul_nonneg (shrink_nonneg hD) (hJ z)
  · intro z
    unfold clip
    exact mul_le_of_le_one_left (hJ z) (shrink_le hD)
  · intro z
    rw [clip_line, shrink_mul hD]
    exact min_le_right _ _
  rw [← JoinBounds.ex_update d J, ← JoinBounds.ex_update d (clip D J d), ← Law.ex_add]
  apply Law.ex_congr
  intro z
  change line J d z = line (clip D J d) d z + max 0 (line J d z - D)
  rw [clip_line, shrink_mul hD]
  rcases le_total (line J d z) D with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

end Diameter250.Faster.Independent.CapClip
