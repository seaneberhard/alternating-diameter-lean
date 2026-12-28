import Six.BlockSplitBound
import Six.BlockAverage
import Six.BlockInput
import Six.BlockMatching
import Six.BlockSquare

/-!
# The power-block data from fixed letters

Paper.tex 1633–1687 and 2751–2777. Combining the two independent matching
laws with the uniform-square law eliminates the per-power cycle hypotheses.
-/

namespace Six.BlockActual

open Equiv GroupDiameter Babai.Alt OnAlt WalkCondition WalkOrbit CostWalk
  BlockNext BlockReady BlockFibres

noncomputable section

theorem facts (n : ℕ) : BlockInput.Facts n := by
  refine ⟨BlockMatching.matching, BlockSquare.generating, ?_⟩
  intro ν hν m a h _ hh χ hc
  obtain ⟨α,β,he,ha,hb,_,ht,_,_,hl,hr⟩ := BlockSplit.split χ hc
  refine ⟨_,_,hl,hr,BlockSplitBound.trace_bound hν m hh hc he ha hb ht ?_⟩
  exact BlockOrbit.avg_bound hν m hh ha hb rfl rfl hl.1 hr.1
    (Fin.castLEEmb hl.2.1.le) (Fin.castLEEmb hr.2.1.le)

variable {n k t : ℕ} {ν : A n → ℝ} {z : OnAlt.Vector n k} {x s ρ : ℝ}

theorem data (hn : Diameter250.Room n) (h : Ready z x s t ν)
    (hl : 0.524 ≤ ρ) (few : ∀ m ≤ M (index x), BlockDelete.Few ν m ρ) :
    Data ν x ρ t :=
  BlockCounts.data hn h hl (BlockInput.derived hn h hl few (facts n))

end
end Six.BlockActual
