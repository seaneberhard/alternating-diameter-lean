import Six.Theorem12
import Six.BlockStop
import Six.MomentState

/-! Assemble all the ordinary, fixed-letter and harmonic bounds, keeping
the remaining finite estimates explicit. -/
noncomputable section
open Real Filter GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceOrdinary
variable {n k : ℕ} {S : Finset (A n)}

structure InitialData (S : Finset (A n)) : Prop where
  level : Level S ((n:ℝ)^(185/100:ℝ)) (start n)
  supply : Orbit622.Supply S
  high : Orbit622.High S

structure Tests (z : Vector n k) (ord : WalkState.Ordinary (A n)) : Prop where
  training : MomentState.Batches z ord
  early : BlockStop.Local z ord
  late : ∀ {x s u r e d l W σ t ν}, WalkState.State z ord x s t ν →
    Choice n x s u r e d l W σ → Hit z s r →
    RouteLayer.Input z s r e ⌈(n:ℝ)^u⌉₊

def ExperimentsAt (n : ℕ) : Prop :=
  ∀ (hn : Room n) {S : Finset (A n)} (gen : Subgroup.closure (S : Set (A n)) = ⊤),
    (n:ℝ)^(6.21999:ℝ) < diam S → WalkSeed.Third S →
    ∀ {k}, 0 < k → k ≤ Fintype.card (A n) →
      ∀ V g (z : Vector n k), SeedData S V g z → Tests z (ordinary hn gen)

theorem of_tests
    (basics : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(6.21999:ℝ) < diam S → InitialData S)
    (counts : ∀ᶠ n : ℕ in atTop, OrbitOrdinary.Counts n)
    (tests : ∀ᶠ n : ℕ in atTop, ExperimentsAt n) :
    Faster.RealBound (6.22:ℝ) := by
  have high : ∀ᶠ n : ℕ in atTop, (10^9:ℝ) ≤ log (log (n:ℝ)) :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop _)
  apply of_experiments
  filter_upwards [eventually_tall,basics,counts,tests,high] with n tall base ids next hl
  intro hn S gen hard
  have data := base gen hard
  have o : Opening S := ⟨gen,hard,data.level⟩
  refine ⟨⟨data.level,data.supply,data.high,OrbitOrdinary.first tall o ids,
    OrbitOrdinary.second tall o ids, OrbitOrdinary.third tall o ids⟩,?_⟩
  intro cap k low top V g z seed
  have e := next hn gen hard cap low top V g z seed
  exact ⟨⟨BlockStop.route hn gen seed hl e.early,
    Training.promote_of_rows hn (Training.rows hn
      (MomentState.estimates hn e.training))⟩,e.late⟩

end Six.OnAlt
#print axioms Six.OnAlt.of_tests
