import Six.MomentState
import Six.MomentRare
import Six.PromoPayment

/-!
# One finite forecast suffices for all harmonic levels of a row

Paper lines 1504–1515, 1584–1592, 3030–3040 and 3102–3151.
Use the actual product mask and keep the unrestricted marginal, including
the dummy record when this mask lies outside the short ball.
-/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open Six.Training Six.CostSaving Six.WalkStabiliser Six.MomentMask
open scoped Classical
namespace Six.MomentForecast

variable {n d k N : ℕ} {x : OnAlt.Vector n d} {ord : WalkState.Ordinary (A n)}
  {μ ν : Law (A n)} {r b c s p out : ℝ}

/-- A common predictor, independent of the harmonic level. Only short
masks in the support of the actual two draws need valid reports. -/
def Available (x : OnAlt.Vector n d) (ord : WalkState.Ordinary (A n))
    (r : ℝ) (μ ν : Law (A n)) (k : ℕ) (c s p out : ℝ) : Prop :=
  let W := ball (WalkState.metric x ord) r
  ∃ F : Finset (Fin n), (n:ℝ)^(499999/1000000:ℝ) ≤ F.card ∧
    Nonempty (PromoBatch.Forecast W (prior p μ ν * μ).support F
      (fun y => y ∈ ball (WalkState.metric x ord) ((radius p s+1)*r))
      (W.card*(n:ℝ)^(-(c-p)*(k:ℝ))) (MomentTraining.width n c p out))

theorem reports (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (hr : 1 ≤ r) (row : CostTrainRow.Valid b c s p out N)
    (orig : Accurate x ord r k μ) (prev : Accurate x ord (s*r) ⌊b*k⌋₊ ν)
    (data : Available x ord r μ ν k c s p out) :
    MomentState.Reports (ball (WalkState.metric x ord) r) μ ν k c p out := by
  obtain ⟨F,many,⟨f⟩⟩ := data
  intro l lo up
  exact ⟨F,many,PromoPayment.tests hn hk small row F many (mask p μ ν)
    (MomentMask.mixes hn hk small row rfl orig prev) lo up rfl rfl rfl
    (MomentRare.condition hn hk small hr row rfl orig prev) f⟩

def Forecasts (x : OnAlt.Vector n d) (ord : WalkState.Ordinary (A n)) : Prop :=
  ∀ q : State, Good x ord q → q.U < (n:ℝ)^(0.0158:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed x ord q.r →
    ∀ v, CostTrain.Selected n q v → ¬ Gain x ord q v →
    ∀ b ∈ CostTrain.tests v, CostTrain.Valid v b →
    ∀ t : ℕ, q.k = (t:ℝ) → start n ≤ t →
    ∀ ν, Accurate x ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ ν →
    ∀ μ, Accurate x ord q.r t μ →
      Available x ord q.r μ ν t (b.c/1000) (b.s/100) (b.p/10000) (b.out/100)

theorem batches (hn : Room n) (data : Forecasts x ord) : MomentState.Batches x ord := by
  intro q good small ku rad free v sel ng b hb valid t ht hlow ν prev μ orig
  have cap : (t:ℝ) ≤ (n:ℝ)^(0.0158:ℝ) := ht ▸ ku.trans small.le
  exact reports hn hlow cap good.size valid.row orig prev
    (data q good small ku rad free v sel ng b hb valid t ht hlow ν prev μ orig)

theorem estimates (hn : Room n) (data : Forecasts x ord) : Estimates x ord :=
  MomentState.estimates hn (batches hn data)

theorem rows (hn : Room n) (data : Forecasts x ord) : RowStep x ord :=
  Training.rows hn (estimates hn data)

#print axioms rows
end Six.MomentForecast
end
