import BuildWalk
import Mathlib.Analysis.Convex.Combination

open Vtlean.NonVN
namespace Diameter250.Faster.Independent.MiniHull

/-- Lift a finite convex combination of payoff vectors to a law on their witnesses. -/
theorem realize {I Y : Type} [Fintype I] {E : Y → I → ℝ} {x : I → ℝ}
    (h : x ∈ convexHull ℝ (Set.range E)) :
    ∃ w : Law Y, ∀ i, x i = w.ex (fun y => E y i) := by
  obtain ⟨J, _, p, z, hp, hsum, hz, hx⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose y hy using (show ∀ j, ∃ y, E y = z j from hz)
  refine ⟨(Law.ofFinset Finset.univ p (fun j _ => hp j) hsum).map y, fun i => ?_⟩
  rw [Law.ex_map, Law.ex_ofFinset]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hy] using congrFun hx.symm i

end Diameter250.Faster.Independent.MiniHull
