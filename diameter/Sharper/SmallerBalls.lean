import LastWindow
import ShortLists
import WeightedScale
import MiniFinish

/-! Entry point for A smaller ball for exponent five. All radii refer
to the original generators. The law b can have unequal masses. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.SmallerBalls
open PowerBase FlatScale

theorem detector : ShortTest.Above ShortTest.specific 2 :=
  ShortLists.detector ShortTest.specific

theorem opening : LastWindow.First :=
  OpenFlat.of_above (10^8) (by norm_num) detector

theorem dichotomy : LastWindow.Alternative := by
  intro n S hn gen j hj
  exact MiniFinish.coding hn gen j hj

theorem step (x : ℝ) (lo : 9070/100000 ≤ x) (hi : x ≤ 11/100) : FlatScale.Window x :=
  LastWindow.window dichotomy opening lo hi (WeightedScale.gap lo hi)

/-- A distribution satisfying (2.1) suffices, without a volume hypothesis. -/
theorem by_law : FlatScale.At (9070/100000) := FlatScale.descend step

/-- For all sufficiently large n, the diameter is at most n^5 if
log |B_(n^2)| ≥ n^.09070. No extra spectral or movement hypothesis. -/
theorem main : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (n:ℝ)^(9070/100000:ℝ) ≤ volume S ((n:ℝ)^2) → diam S ≤ (n:ℝ)^5 :=
  FlatScale.finish step

end Diameter250.Faster.Independent.SmallerBalls
end
