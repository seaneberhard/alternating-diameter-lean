import PowerMix
import PowerBridge
import SameClip

/-! Clipping at the opening step for arbitrary laws on the alternating group. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.OpenFlatClip
open PowerBase

/-- Each component contributes one quarter of its Dirichlet form to the lazy walk. -/
theorem defect {n p : ℕ} (b V : Law (A n)) (f : Tuples n (p+1) → ℝ) :
    b.ex (Coord.dev f) + V.ex (Coord.dev f) =
      8 * (Babai.energy f - Babai.pairing f ((RandomPrefix.asMean (W₀ b V)).act f)) := by
  have dev (μ : Law (A n)) : μ.ex (Coord.dev f) = 2 * D μ f :=
    PowerBase.displacement μ f
  rw [dev b, dev V, BuildWalk.pairing_as_ex (W := W₀ b V)
    (w := RandomPrefix.asMean (W₀ b V)) (fun _ => rfl)]
  change 2 * D b f + 2 * D V f = 8 * D (W₀ b V) f
  rw [PowerMix.D_W₀]
  ring

/-- Use the same walk at degree p to control the cost of deleting heavy faces. -/
theorem clip_sharp {n p : ℕ} {b V : Law (A n)} {d τ : ℝ}
    (prev : Gap (W₀ b V) (Tuples n p) d) (hd : 0 < d) (hp : p ≤ n)
    (hτ : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ τ)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1) :
    Babai.energy (f - Coord.clip f τ) ≤ (2*((p:ℝ)+1)/d) *
      (b.ex (Coord.dev f) + V.ex (Coord.dev f)) := by
  have bound := (PowerBridge.gap_iff_pairing (W₀ b V) (Tuples n p) d).mp prev
  rw [defect b V f, div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm _ d]
  exact (SameClip.clip_form bound hd.le hp hτ f hf).trans_eq (by ring)

end Diameter250.Faster.Independent.OpenFlatClip
end
