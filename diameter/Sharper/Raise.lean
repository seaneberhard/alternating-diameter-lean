import RaiseIter
import RaiseLift
import CapStep

/-! Uniform tail control in the smaller-ball argument, §1.
At every scale the new tensor has at least 2q-1 inputs. This is the
only point where the deduction uses the result for larger arities. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.Raise
variable {cfg : ShortTest.Settings}
open Core

variable {P : Type} [Fintype P] [DecidableEq P]

theorem capped {C : ℝ} : RaiseLift.Capped P C := by
  intro m n nz F H ν T B W D hn hmix hc hf hh hmf hmh hrow hline hcut ht hmax hw hd c
  have hw' : W ^ (Fintype.card (Fin m) - 1) ≤ B ^ (Fintype.card (Fin m) - 1) * n := by
    simpa only [Fintype.card_fin] using hw
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (CapStep.controls (F := F) (H := H) (ν := ν) (B := B) (Fin m) hn hmix hc hf hh
      hmf hmh hrow hline hcut ht hmax hw' hd c)

/-- Any positive reciprocal power is an admissible cutoff. Both constants
are chosen before n, and work simultaneously for all laws and arrays. -/
theorem tail [Nonempty P] {C : ℝ} (hq : 2 ≤ Fintype.card P)
    (above : ShortTest.Above cfg (2 * Fintype.card P - 1)) (hc : 1 ≤ C)
    (M : ℝ) (hm : 0 < M) (j : ℕ) (hj : 1 ≤ j) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
        ShortTest.Inputs cfg b V → lines X C → b.ex (err X) + V.ex (err X) ≤ ε →
        weight (ker X (B * (n:ℝ) ^ (1/(j:ℝ) - 1))) ≤ M :=
  RaiseCore.convert_tail (RaiseIter.iter hq above hc (RaiseLift.lift hc capped) M hm j hj)

end Diameter250.Faster.Independent.Raise
end
