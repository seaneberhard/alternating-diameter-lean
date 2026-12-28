import Six.Remaining
import Six.TrainingSamples
import Six.RouteEarly
import Six.RouteUniform

/-! The same permutation estimates serve all the fixed-letter exits. -/
noncomputable section
open Real Filter GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt

theorem experiments {n : ℕ} (earlyLate : RouteUniform.Tests n)
    (train : Training.Samples n) : ExperimentsAt n := by
  intro hn S gen _ cap k _ _ V u z seed
  have route : RouteGiven.Experiments n := RouteUniform.experiments hn earlyLate
  refine ⟨MomentForecast.batches hn (Training.forecasts hn gen seed cap train),
    RouteEarly.local_input hn route,?_⟩
  intro x s u r e d l W σ t ν _ ch _
  have hs : 1 ≤ s := (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 0.71865)).trans ch.large
  exact RouteGiven.input hn route hs ch.limits.rho_high ch.limits.target

end Six.OnAlt
#print axioms Six.OnAlt.experiments
