import Six.Upstream
import Six.Intermediate
import Six.TrainingFactory
import Six.LateCatalogue
import Six.RouteFinish

/-! The final reduction uses two elementary counts of permutation paths.
The ordinary opening by itself suffices for the intermediate exponent. -/
noncomputable section
open Real Filter GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Endgame

theorem late {n : ℕ} (hn : Room n) (br : LateCatalogue.Branch)
    (train : Training.Samples n) : OnAlt.ExperimentsAt n := by
  intro h S gen _ cap k _ _ V u z seed
  have route : RouteGiven.Experiments n :=
    RouteFinish.experiments hn (LateCatalogue.counts br hn)
  refine ⟨MomentForecast.batches h (Training.forecasts h gen seed cap train),
    RouteEarly.local_input hn route,?_⟩
  intro x s u r e d l W σ t ν _ ch _
  have hs : 1 ≤ s := (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 0.71865)).trans ch.large
  exact RouteGiven.input hn route hs ch.limits.rho_high ch.limits.target

theorem finish (early : ∀ᶠ n : ℕ in atTop, OrbitFresh.Tests n)
    (br : LateCatalogue.Branch) : Faster.RealBound (6.22:ℝ) := by
  apply Upstream.bound early
  filter_upwards [eventually_room,Training.eventually_samples] with n hn train
  exact late hn br train

end Six.Endgame
#print axioms Six.Endgame.finish
