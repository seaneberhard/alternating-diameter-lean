import BuildWalk
import VariableWalk
import PowerBase

/-! Present the same weighted walk as a finite distribution and as a linear mean.
The ambient set for the mean is the whole alternating group. All information
about word length stays with the support of the original distribution. -/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.WeightedWalk
open BuildWalk (step moving reversible dominates step_ex moving_ex pairing_as_ex)

variable {n t : ℕ} {d : ℝ}

/-- Symmetrise and insert a half wait without changing the chosen walk. -/
theorem build (ν : Law (A n)) :
    ∃ w v : Babai.Law (univ : Finset (A n)),
      (∀ f, (step ν).ex f = w.mean f) ∧
      (∀ f, (step ν).ex (fun h => f h⁻¹) = (step ν).ex f) ∧
      (∀ h, ν.mass h ≤ 4 * (step ν).mass h) ∧
      (∀ f, w.mean f = (f 1 + v.mean f)/2) ∧
      (∀ f, v.mean f = (ν.ex f + ν.ex (fun h => f h⁻¹))/2) :=
  ⟨(RandomPrefix.asMean (step ν)).enlarge (subset_univ _),
    (RandomPrefix.asMean (moving ν)).enlarge (subset_univ _),
    fun _ => rfl, reversible ν, dominates ν, step_ex ν, moving_ex ν⟩

/-- The upper Rayleigh bound alone gives the same Dirichlet gap. -/
theorem gap {W : Law (A n)} {B : Finset (A n)} {w : Babai.Law B}
    (same : ∀ f, W.ex f = w.mean f) (best : Opening.Maximal w t d) :
    PowerBase.Gap W (Tuples n t) d := by
  intro f hf
  rw [PowerBase.D, ← pairing_as_ex same f f]
  linarith only [best.1 f hf]

/-- All tuple lengths use one fixed walk, including the waiting step. -/
theorem buildW₁ (b V : Law (A n)) :
    ∃ w v : Babai.Law (univ : Finset (A n)),
      (∀ f, (PowerBase.W₁ b V).ex f = w.mean f) ∧
      PowerBase.Symm (PowerBase.W₁ b V) ∧
      (∀ h, (PowerBase.conv b V).mass h ≤ 4 * (PowerBase.W₁ b V).mass h) ∧
      (∀ f, w.mean f = (f 1 + v.mean f)/2) ∧
      (∀ f, v.mean f = ((PowerBase.conv b V).ex f +
        (PowerBase.conv b V).ex (fun h => f h⁻¹))/2) ∧
      ∀ t d, Opening.Maximal w t d → PowerBase.Gap (PowerBase.W₁ b V) (Tuples n t) d := by
  obtain ⟨w,v,same,rev,dom,wait,move⟩ := build (PowerBase.conv b V)
  exact ⟨w,v,same,rev,dom,wait,move,fun _ _ best => gap same best⟩


end Diameter250.Faster.Independent.WeightedWalk
end
