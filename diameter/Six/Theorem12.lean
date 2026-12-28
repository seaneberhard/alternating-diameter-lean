import Six.PromotionStop
import Six.OrbitComplete
import Six.TraceOpenTests
import Six.WalkComplete
import Six.NestWalk
import Six.RouteLayer
import Six.TrainingLayers
import Six.OrbitOrdinary

/-! The residual input to the 6.22 proof. -/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceOrdinary
variable {n k : ℕ} {S : Finset (A n)}

structure OrdinaryData (S : Finset (A n)) : Prop where
  level : Level S ((n:ℝ)^(185/100:ℝ)) (start n)
  supply : Orbit622.Supply S
  high : Orbit622.High S
  first : Routes S 2.33001 0.51999 2.479 0.03995
  second : Orbit622.OpeningLaw S → Routes S 1.1251 0.5054 1.172 0.0107
  third : Routes S 2.54351 0.52649 2.742 0.05295

theorem opening (hn : Tall n) (amp : Initial.Ample n) (cl : TraceCover.Climb n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hard : (n:ℝ)^(6.21999:ℝ) < diam S)
    (w : OrdinaryData S) : StartResult S ∧ WalkSeed.Third S := by
  have o : Opening S := ⟨gen,hard,w.level⟩
  exact ⟨OrbitComplete.opening hn amp gen w.supply w.high (o.small hn.toRoom cl)
    (o.first_routes hn.toRoom cl w.first)
    (fun op => o.second_routes hn.toRoom cl op (w.second op)),
    o.third_routes hn.toRoom cl w.third⟩

structure Experiments (z : Vector n k) (ord : WalkState.Ordinary (A n)) : Prop where
  training : Training.Local z ord
  routes : ∀ {x s u r e d l W σ t ν}, WalkState.State z ord x s t ν →
    Choice n x s u r e d l W σ → Hit z s r →
    RouteLayer.Input z s r e ⌈(n:ℝ)^u⌉₊

theorem experiment_inputs (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    {V : Law (A n)} {g : A n} {z : Vector n k} (seed : SeedData S V g z)
    (cap : WalkSeed.Third S)
    (tests : Experiments z (ordinary hn gen)) : LocalInputs z (ordinary hn gen) := by
  refine ⟨Training.prepared hn gen seed tests.training,?_,?_⟩
  · intro x s u r e d l w σ t ν h ch hit
    have hs : 1 ≤ s := (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 0.71865)).trans ch.large
    have build := RouteLayer.build hn ch (tests.routes h ch hit)
    obtain ⟨a,ne,short,fix⟩ := hit
    exact RouteLate.late hn seed hs ch.limits ch.tree ch.lower ch.upper.le ch.radius ch.cheap
      (fun _ hm => NestWalk.accuracy hn h hm) build short ne fix
  · intro x s u r e d l w σ t ν h ch no _
    exact WalkComplete.reading hn gen seed cap h ch no

/-- Conditional on the short-word and local constructions. -/
theorem of_experiments
    (work : ∀ᶠ n : ℕ in atTop, ∀ (hn : Room n) {S : Finset (A n)}
      (gen : Subgroup.closure (S : Set (A n)) = ⊤), (n:ℝ)^(6.21999:ℝ) < diam S →
        OrdinaryData S ∧ (WalkSeed.Third S → ∀ {k}, 0 < k → k ≤ Fintype.card (A n) →
          ∀ V g (z : Vector n k), SeedData S V g z → Experiments z (ordinary hn gen))) :
    Faster.RealBound (6.22:ℝ) := by
  apply uniform_of_local
  filter_upwards [eventually_tall, Initial.eventually_ample, TraceCover.climb, work]
    with n tall amp cl make
  intro hn S gen hard
  obtain ⟨wd,tests⟩ := make hn gen hard
  obtain ⟨op,cap⟩ := opening tall amp cl gen hard wd
  refine ⟨op,?_⟩
  intro k lo hi V g z seed
  exact experiment_inputs hn gen seed cap (tests cap lo hi V g z seed)

end Six.OnAlt
#print axioms Six.OnAlt.of_experiments
