import Six.RouteExitRows
import Six.RouteExitTuple
import Six.BlockMix

/-! The tuple trace for the initial law in paper.tex, lines 3236–3246.
The trace of its Gram law equals the collision sum of the original walk. -/

namespace Six.SeedTrace

open Babai.Alt Diameter250 GroupDiameter RouteExitKernel WalkCondition

/-- Relative accuracy of the tuple law gives the required initial bound
before the first independent uniform factor is added. -/
theorem bound {n t : ℕ} (hn : Room n) (ht : t ≤ n) (htpos : 0 < t)
    (a : Law (A n))
    (hmix : (RandomPrefix.asMean a).Mixes (Tuples n t) (precision n t)) :
    fixedTrace (Tuple n t) (gram a.mass) ≤ 5/4 := by
  have hc := RouteExitTuple.collisions_le (V := a) (ε := precision n t) ht hmix
  rw [collisions_eq_fixedTuples, ← BlockMix.extend_symmetrize, BlockMix.tuple_trace,
    BlockMix.mass_symmetrize] at hc
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by have := hn.size; omega)
  have hp : (4 : ℝ) ≤ (n : ℝ) ^ (10 * t) :=
    hn4.trans (le_self_pow₀ hn.one.le (by omega))
  have hε : precision n t ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp
  linarith only [hc, hε]

end Six.SeedTrace
