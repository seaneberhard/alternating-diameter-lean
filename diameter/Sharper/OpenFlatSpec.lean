import LazyStep
import PowerBridge

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.OpenFlatSpec
open PowerBase

/-- If the same lazy walk loses its gap when the degree increases, the
extremal vector at the higher degree has zero last-coordinate marginal. -/
theorem witness {n p : ℕ} {b V : Law (A n)} {d δ : ℝ}
    (hn : p+1 < n) (hd : δ ≤ d)
    (prev : Gap (W₀ b V) (Tuples n p) d)
    (bad : ¬ Gap (W₀ b V) (Tuples n (p+1)) δ) :
    ∃ f : Tuples n (p+1) → ℝ, Babai.energy f = 1 ∧
      Babai.marginal (Coord.face none) f = 0 ∧
      Babai.energy f - Babai.pairing f ((RandomPrefix.asMean (W₀ b V)).act f) < δ := by
  obtain ⟨gap,best⟩ := Opening.spectrum (W := W₀ b V) (w := RandomPrefix.asMean (W₀ b V))
    (fun _ => rfl) (BuildWalk.reversible (BuildWalk.half b V))
  have top := best (p+1) (by omega) hn
  have small : gap (p+1) < δ := by
    apply lt_of_not_ge
    intro ge
    apply bad
    apply (PowerBridge.gap_iff_pairing _ _ _).mpr
    intro g hg
    exact (top.1 g hg).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ge 1) (Babai.energy_nonneg g))
  have lower := (PowerBridge.gap_iff_pairing _ _ _).mp prev
  obtain ⟨f,unit,zero,corr⟩ := LazyStep.witness lower top (small.trans_le hd)
  refine ⟨f,unit,zero,?_⟩
  rw [unit,corr,sub_sub_cancel]
  exact small

end Diameter250.Faster.Independent.OpenFlatSpec
end
