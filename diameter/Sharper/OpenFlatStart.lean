import ShortTest
import PowerBridge
import PowerMix

/-! Base case for the lazy walk of Section 1 of smaller-balls.tex. -/
noncomputable section
open Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.OpenFlatStart
variable {cfg : ShortTest.Settings}

/-- Pair mixing alone supplies the starting gap, regardless of the first law. -/
theorem start {n : ℕ} {b V : Law (A n)} (hn : 100 ≤ n) (h : ShortTest.Inputs cfg b V) :
    PowerBase.Gap (PowerBase.W₀ b V) (Tuples n 2) (1/8) := by
  have hp : precision n 2 ≤ 1/2 := (precision_small hn (by decide : 1 ≤ 2)).trans (by norm_num)
  have hv := PowerBridge.gap_of_mixes_of_same (μ := V) (w := RandomPrefix.asMean V)
    (fun _ => rfl) (by norm_num : (0:ℝ) ≤ 1/2) (h.2.2.weaken hp)
  intro f hf
  rw [PowerMix.D_W₀]
  linarith only [hv f hf, PowerBase.D_nonneg b f]

end Diameter250.Faster.Independent.OpenFlatStart
end
