import PowerBase
import EntryMix

/-!
The same finite distribution can be used on its exact support or on a larger
word ball. A Dirichlet gap gives squared damping for a reversible positive
operator. In the reverse direction Cauchy–Schwarz alone suffices.
-/
noncomputable section
namespace Diameter250.Faster.Independent.PowerBridge
open PowerBase BuildWalk RandomPrefix

variable {G : Type*} [Group G] {T : Finset G} {μ : Law G} {w : Babai.Law T}

theorem gap_iff_pairing_of_same (same : ∀ f, μ.ex f = w.mean f)
    (X : Type*) [Fintype X] [MulAction G X] (δ : ℝ) :
    Gap μ X δ ↔ ∀ f : X → ℝ, Babai.centered f →
      Babai.pairing f (w.act f) ≤ (1 - δ) * Babai.energy f := by
  constructor
  · intro h f hf
    have h' := h f hf
    unfold D at h'
    rw [pairing_as_ex same]
    linarith only [h']
  · intro h f hf
    have h' := h f hf
    rw [pairing_as_ex same] at h'
    unfold D
    linarith only [h']

theorem gap_iff_pairing (μ : Law G) (X : Type*) [Fintype X] [MulAction G X] (δ : ℝ) :
    Gap μ X δ ↔ ∀ f : X → ℝ, Babai.centered f →
      Babai.pairing f ((asMean μ).act f) ≤ (1 - δ) * Babai.energy f :=
  gap_iff_pairing_of_same (μ := μ) (w := asMean μ) (fun _ => rfl) X δ

variable {X : Type*} [Fintype X] [MulAction G X] {δ : ℝ}

theorem damps_of_same (same : ∀ f, μ.ex f = w.mean f)
    (hμ : PowerBase.Symm μ) (hp : ∀ f : X → ℝ, 0 ≤ μ.ex (corr f f))
    (hd : δ ≤ 1) (h : Gap μ X δ) : w.Damps X ((1 - δ)^2) := by
  refine EntryMix.damps_of_rayleigh (sub_nonneg.mpr hd) (self_adjoint same hμ) ?_
    ((gap_iff_pairing_of_same same X δ).mp h)
  intro f
  rw [pairing_as_ex same]
  exact hp f

theorem damps (hμ : PowerBase.Symm μ) (hp : ∀ f : X → ℝ, 0 ≤ μ.ex (corr f f))
    (hd : δ ≤ 1) (h : Gap μ X δ) : (asMean μ).Damps X ((1 - δ)^2) :=
  damps_of_same (w := asMean μ) (fun _ => rfl) hμ hp hd h

/-- In particular the law giving the norm estimate may be asymmetric. -/
theorem gap_of_damps_of_same (same : ∀ f, μ.ex f = w.mean f)
    (hd : δ ≤ 1) (h : w.Damps X ((1 - δ)^2)) : Gap μ X δ := by
  apply (gap_iff_pairing_of_same same X δ).mpr
  intro f hf
  have ef := Babai.energy_nonneg f
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.mpr hd) ef))
  calc
    _ ≤ Babai.energy f * Babai.energy (w.act f) := Babai.pairing_sq _ _
    _ ≤ Babai.energy f * ((1 - δ)^2 * Babai.energy f) :=
      mul_le_mul_of_nonneg_left (h f hf) ef
    _ = ((1 - δ) * Babai.energy f)^2 := by ring

theorem gap_of_damps (hd : δ ≤ 1) (h : (asMean μ).Damps X ((1 - δ)^2)) :
    Gap μ X δ :=
  gap_of_damps_of_same (w := asMean μ) (fun _ => rfl) hd h

theorem gap_iff_damps (hμ : PowerBase.Symm μ)
    (hp : ∀ f : X → ℝ, 0 ≤ μ.ex (corr f f)) (hd : δ ≤ 1) :
    Gap μ X δ ↔ (asMean μ).Damps X ((1 - δ)^2) :=
  ⟨damps hμ hp hd, gap_of_damps hd⟩

/-- The relative pointwise estimate can also be read back as a gap. -/
theorem gap_of_mixes_of_same (same : ∀ f, μ.ex f = w.mean f)
    {ε : ℝ} (he : 0 ≤ ε) (h : w.Mixes X ε) : Gap μ X (1 - ε) := by
  apply gap_of_damps_of_same same (sub_le_self _ he)
  rw [sub_sub_cancel]
  exact h.damps


end Diameter250.Faster.Independent.PowerBridge
end
