import Six.TrainingColour

/-! The training construction reduces to a finite experiment involving
only the seed permutation, a symmetric set of permutations, and the row. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
open scoped Classical
variable {n : ℕ}

def Samples (n : ℕ) : Prop :=
  ∀ [NeZero n] (u : A n) (d : ℕ) [Nonempty (CyclePredict.colour u.val d)]
      (v : CostTrain.Column) (b : CostTrainRow.Row) (t : ℕ) (W : Finset (A n)),
    let F := CyclePredict.colour u.val d
    let U := CostTrain.xi v b * log W.card
    v ∈ CostTrain.columns → b ∈ CostTrain.tests v → CostTrain.Valid v b →
    0.56 ≤ (v.delta:ℝ)/100 → (v.delta:ℝ)/100 ≤ 1 →
    CyclePredict.Peak u.val d → ((F.card):ℝ) ≤ (n:ℝ)^(0.524:ℝ) →
    (n:ℝ)^(499999/1000000:ℝ) ≤ F.card →
    W.Nonempty → (∀ g ∈ W, g⁻¹ ∈ W) →
    (∀ {m : ℕ} (x : Fin m → Fin n), ((peak F W x).card:ℝ) ≤ exp U) →
    0.498*(t:ℝ)*log n ≤ U → log (n:ℝ)^2 ≤ t →
    log (W.card:ℝ) < (n:ℝ)^(0.0158:ℝ) →
    Nonempty (Trial u d v b W U)

theorem forecasts {k : ℕ} {S : Finset (A n)} {z : OnAlt.Vector n k}
    {V : Law (A n)} {g : A n}
    (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V g z) (cap : WalkSeed.Third S) (samp : Samples n) :
    MomentForecast.Forecasts z (ordinary hn gen) := by
  intro q good small ku _ free v sel ng b hb paid t ht lo ν mask μ orig
  have inst : NeZero n := ⟨by have := hn.size; omega⟩
  obtain ⟨d,best⟩ := CyclePredict.peak_exists g.val
  have letters : Nonempty (CyclePredict.colour g.val d) :=
    nonempty_coe_sort.mpr best.positive
  let W := WalkBuild.ball z (ordinary hn gen) q.r
  have same : q.U = log (W.card:ℝ) := good.vol
  obtain ⟨size,lists,price,_⟩ := peak_limits hn gen seed cap good small ku free sel ng
    paid ht lo mask orig best
  have closed (y : A n) (hy : y ∈ W) : y⁻¹ ∈ W := by
    let M := WalkState.metric z (ordinary hn gen)
    change y⁻¹ ∈ WalkStabiliser.ball M q.r
    rw [WalkStabiliser.mem_ball M, WalkStabiliser.len,
      TraceQuotients.ell_inv _ _ _ M.inv]
    exact (WalkStabiliser.mem_ball M).mp hy
  obtain ⟨l,h⟩ := WalkTrainPower.range sel
  have up := colour_bound hn gen seed cap free sel best
  suffices Nonempty (Trial g d v b W (CostTrain.xi v b*q.U)) from
    this.elim (use_trial hn gen seed cap good small ku free sel ng paid ht lo mask orig best)
  rw [same] at lists price small ⊢
  exact samp g d v b t W sel.1 hb paid l h best up size
    ⟨1,WalkStabiliser.ball_one _ q.hr.le⟩ closed lists price ((start_sq n).trans
      (Nat.cast_le.mpr lo)) small

end Six.Training
#print axioms Six.Training.forecasts
