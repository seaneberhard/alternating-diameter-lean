import Structure.Rich
import Structure.Fixed
import Structure.Pair
import Residual.Obstruction

/-!
# The structural information forced by large diameter

All the consequences, including both volume bounds, the shortening of
conjugators and the estimates at a first failure, use the same test vector.
-/
open Real Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain
open Ten.Passage.Chain.Residual ShortNormal
open scoped Classical
noncomputable section
namespace ShortCycles
open FromSeed (motion)

structure Remaining {n k : ℕ} (S : Set (A n)) (ξ : SumSpace (A n) k) : Prop
    extends Counterexample S ξ where
  rich : RichAt S.toFinset
  early : Residual.Regular (combined (A n) k) ξ 1.092 1.055 0.037
  late : Residual.Regular (combined (A n) k) ξ 1.739 1.639 0.10
  short : Logs (motion ξ)
  many : Abundant (motion ξ)
  atFailure : AtFailure (motion ξ)

theorem remaining (growth : WordGrowth) (strong : StrongGrowth) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
    (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley S).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, Remaining S ξ := by
  filter_upwards [obstruction growth,ShortNormal.rich strong,
    Ten.Passage.Chain.Residual.regular.{0},Residual.logs.{0},Residual.abundant.{0},Residual.atFailure.{0}]
    with n first wide reg short many fail
  intro S gen big
  obtain ⟨k,ξ,base⟩ := first S gen big
  have rich := wide S.toFinset (by simpa only [Set.coe_toFinset] using gen)
    (by simpa only [Set.coe_toFinset] using big)
  obtain ⟨a,b⟩ := reg base.tests
  exact ⟨k,ξ,base,rich,a,b,(short base.tests).2,many base.tests,fail base.tests⟩

#print axioms remaining
end ShortCycles
end

