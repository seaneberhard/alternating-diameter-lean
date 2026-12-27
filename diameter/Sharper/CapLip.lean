import CapScalar
import CapMove
import JoinBounds

namespace Diameter250.Faster.Independent.CapLip
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.CapBase
open Babai.Alt

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]

/-- Average the line estimate by resampling the clipped coordinate. -/
theorem clip_lipschitz {D : ℝ} (hD : 0 < D) {J K : Input P n → ℝ}
    (hJ : ∀ z, 0 ≤ J z) (hK : ∀ z, 0 ≤ K z) (d : P) :
    (unif (Input P n)).ex (fun z => |clip D J d z - clip D K d z|) ≤
      2 * (unif (Input P n)).ex (fun z => |J z - K z|) := by
  rw [← JoinBounds.ex_update d (fun z => |clip D J d z - clip D K d z|),
      ← JoinBounds.ex_update d (fun z => |J z - K z|), ← Law.ex_const_mul]
  apply Law.ex_mono
  intro z
  simp only [clip, line_update]
  exact CapScalar.lip (unif (Fin n)) hD
    (u := fun x => J (Function.update z d x))
    (v := fun x => K (Function.update z d x))
    (fun _ => hJ _) (fun _ => hK _)

/-- A single line clipping multiplies the variation under relabelling by at most two. -/
theorem clip_variation {D : ℝ} (hD : 0 < D) {J : Input P n → ℝ}
    (hJ : ∀ z, 0 ≤ J z) (d : P) (g : A n) :
    (unif (Input P n)).ex (fun z => |clip D J d z - clip D J d (move g z)|) ≤
      2 * (unif (Input P n)).ex (fun z => |J z - J (move g z)|) := by
  simpa only [CapMove.clip_move] using
    clip_lipschitz hD hJ (K := fun z => J (move g z)) (fun _ => hJ _) d


end Diameter250.Faster.Independent.CapLip
