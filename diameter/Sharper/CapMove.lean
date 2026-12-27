import CapBase

/-! A common permutation of the letters commutes with clipping a coordinate. -/
noncomputable section
open Babai.Alt
namespace Diameter250.Faster.Independent.CapMove
open Core CapBase

theorem line_move {P : Type} [DecidableEq P] {n : ℕ} [NeZero n]
    (J : Input P n → ℝ) (d : P) (g : A n) (z : Input P n) :
    line J d (move g z) = line (fun w => J (move g w)) d z := by
  unfold line
  refine (ex_unif_equiv g.val (fun x => J (Function.update (move g z) d x))).symm.trans ?_
  apply Law.ex_congr
  intro x
  apply congrArg J
  funext i
  by_cases h : i = d <;> simp [move, h]

theorem clip_move {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    (D : ℝ) (J : Input P n → ℝ) (d : P) (g : A n) (z : Input P n) :
    clip D J d (move g z) = clip D (fun w => J (move g w)) d z := by
  unfold clip
  rw [line_move]

end Diameter250.Faster.Independent.CapMove
end
