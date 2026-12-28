import Six.RouteDirty
import Six.RouteUniformMeet

/-! Six estimates on pairs of uniform permutations give the shared
experiment for the fixed-letter arguments, paper.tex 1894–1914,
2380–2391 and 2664–2673. The two conjugators in the application can
have any law satisfying the tuple marginal condition. -/
noncomputable section
namespace Six.RouteUniform

open Real Babai.Alt Diameter250 RouteDirty

variable {n : ℕ}

/-- The single and pair collisions, the first and second moments of the
candidate set, and the two failure estimates are all uniform counts.
The hypothesis involves no generating set or representation vector. -/
def Tests (n : ℕ) : Prop :=
  ∀ (w : A n) (h : ℕ), (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ) →
    (start n:ℝ) ≤ (NestSquare.fixed w.val)^2/(3*n) →
    NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ) →
    RouteUniformMeet.Tests w h ∧ RouteFreshMom.Tests w h ∧ RouteDirty.Tests w h

theorem experiments (hn : Room n) (tests : Tests n) : RouteGiven.Experiments n := by
  intro m h w P hm _ ht hf hf2 mix
  obtain ⟨collision,fresh,dirty⟩ := tests w h ht ((Nat.cast_le.mpr hm).trans hf) hf2
  have htn := fits hn ht
  have counts := RouteUniformMeet.counts hn htn mix le_rfl collision
  exact ⟨RouteMeet.one hn ht hf2 counts,RouteMeet.two hn ht hf2 counts,
    avg hn htn mix dirty,supply hn htn mix hm hf fresh dirty⟩

end Six.RouteUniform

#print axioms Six.RouteUniform.experiments
#print axioms Six.RouteGiven.input
#print axioms Six.RouteGiven.early
