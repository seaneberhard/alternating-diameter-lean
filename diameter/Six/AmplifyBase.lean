import Six.TrainingRows
import Six.AmplifyLength
import Six.AmplifyEnergy
import Reduction.Records

/-! The common product walk at one training state. Lines 1504–1539 and
3102–3107. The unamplified law on the left is always the original law. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt RouteExitKernel.RandomPrefix
variable {n j k t : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {r γ : ℝ} {μ : Law (A n)} {B : Finset (A n)}

def prodMean (μ : Law (A n)) (hb : B.Nonempty) : Babai.Law (univ : Finset (A n)) :=
  (asMean μ).product (Babai.Law.uniform hb) (fun _ _ _ _ => mem_univ _)

theorem prod_eq (μ : Law (A n)) (hb : B.Nonempty) {X : Type} [MulAction (A n) X]
    (f : X → ℝ) :
    (asMean (μ * unifOn B hb)).act f = (prodMean μ hb).act f := by
  funext x
  change (μ * unifOn B hb).ex (fun g => f (g • x)) =
    μ.ex (fun g => ((B.card:ℝ)⁻¹ * ∑ h ∈ B, f ((g*h) • x)))
  simp_rw [GroupDiameter.ex_mul,ex_unifOn,inv_mul_eq_div]

def Layers (μ : Law (A n)) (hb : B.Nonempty) (k t : ℕ) (γ : ℝ) : Prop :=
  ∀ i, k < i → i ≤ t → OnLayer (prodMean μ hb) i ((n:ℝ)^(-γ*(k:ℝ)))

theorem layers (hn : Room n) (hb : B.Nonempty) (hk : k ≤ t) (ht : t+2 ≤ n)
    (hg : γ ≤ 0.014) (mix : (asMean μ).Mixes (Tuples n k) ((n:ℝ)^(-0.105*(k:ℝ))))
    (next : Layers μ hb k t γ) :
    (asMean (μ * unifOn B hb)).Damps (Tuples n t) ((n:ℝ)^(-γ*(k:ℝ))) := by
  have low : ((n:ℝ)^(-0.105*(k:ℝ)))^2 ≤ (n:ℝ)^(-γ*(k:ℝ)) := by
    rw [← Real.rpow_mul_natCast hn.pos.le]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k]
  have start : (prodMean μ hb).Damps (Tuples n k) ((n:ℝ)^(-γ*(k:ℝ))) :=
    (mix.damps.mono low).right (Babai.Law.uniform hb) (fun _ _ _ _ => mem_univ _)
  intro f hf
  rw [prod_eq]
  exact all_layers hk ht start next f hf

theorem ball_info (hb : (WalkStabiliser.ball (WalkState.metric z ord) r).Nonempty) :
    let C := unifOn _ hb
    (∀ g, C.mass g⁻¹ = C.mass g) ∧
    (∀ g, C.mass g ≠ 0 → ord.L g ≤ ord.R * r^2) ∧ Energy z C ≤ r^2 := by
  let B := WalkStabiliser.ball (WalkState.metric z ord) r
  have both (g : A n) (hg : g ∈ B) :
      max (TraceFinal.D z g) (√(ord.L g / ord.R)) ≤ r :=
    (WalkStabiliser.mem_ball (WalkState.metric z ord)).mp hg
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro g
    have eq : g⁻¹ ∈ B ↔ g ∈ B := by
      unfold B
      rw [WalkStabiliser.mem_ball, WalkStabiliser.mem_ball, WalkStabiliser.len,
        WalkStabiliser.len,TraceQuotients.ell_inv _ _ _ (WalkState.metric z ord).inv]
    unfold B at eq
    simp only [mass_unifOn,eq]
  · intro g hg
    have hmem : g ∈ B := by
      by_contra bad
      exact hg (by rw [mass_unifOn,ite_eq_right bad])
    rw [mul_comm, ← div_le_iff₀ ord.pos]
    exact (sqrt_le_iff.mp (max_le_iff.mp (both g hmem)).2).2
  rw [RouteExitEnergy.energy_expectation]
  apply Law.ex_le_const_support
  rw [support_unifOn]
  exact fun g hg => pow_le_pow_left₀ (norm_nonneg _) (max_le_iff.mp (both g hg)).1 2

end Six.Training
