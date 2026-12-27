import FineFinish
import FineWindow
import SharpClimb

/-! The smaller-ball result with the improved exponent 0.08980.
The five-page proof with its original constants is in SmallerBalls.lean. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.FinerBalls

theorem close : FineWindow.End :=
  FineFinish.finish fun hn past ready m => SharpClimb.climb hn past ready m

theorem by_law : FlatScale.At (8980/100000) :=
  FineScale.descend (FineWindow.window close)

theorem main : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (n:ℝ)^(8980/100000:ℝ) ≤ volume S ((n:ℝ)^2) → diam S ≤ (n:ℝ)^5 :=
  FineScale.finish (FineWindow.window close)

end Diameter250.Faster.Independent.FinerBalls
end
