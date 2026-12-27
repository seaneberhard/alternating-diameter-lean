import TensorClip
import TensorRatio
import LazyDefect
import SameHeavy
import SameVariance

/-!
Section 5 uses the gap of the same walk at degree p.  Apply `clip_form`
to the unit vector from `LazyStep.witness`.  Each of the p+1 row norms
has variance controlled by the original Dirichlet form.  The heavy-face
bound and the union bound count all simultaneous deletions.  In `clip_loss`
the ratio hypothesis holds eventually by `TensorRatio.tuple_ratio`.
The lazy defect identity uses the same two laws as the grid test.
-/
noncomputable section
open Finset Vtlean.NonVN
open Babai.Alt hiding face
namespace Diameter250.Faster.Independent.SameClip
open Core Coord
variable {n p : ℕ} {S B : Finset (A n)} {R r d τ : ℝ}
variable {μ : Babai.Law (ball S r)} {w v : Babai.Law B}

/-- The clipping estimate for a general walk with a preceding gap. -/
theorem clip_form
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (hd : 0 ≤ d) (hp : p ≤ n)
    (hτ : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ τ)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1) :
    d * Babai.energy (f - clip f τ) ≤
      16 * ((p:ℝ)+1) * (Babai.energy f - Babai.pairing f (w.act f)) := by
  have hface (c : Option (Fin p)) :
      d * FixedMass.loss (face c) f τ ≤
        16 * (Babai.energy f - Babai.pairing f (w.act f)) := by
    apply le_trans (mul_le_mul_of_nonneg_left (SameHeavy.face_loss f hf hτ c) hd)
    rw [mul_left_comm d (16:ℝ)]
    exact mul_le_mul_of_nonneg_left (SameVariance.face hp prev f c) (by norm_num)
  calc
    _ ≤ d * ∑ c : Option (Fin p), FixedMass.loss (face c) f τ :=
      mul_le_mul_of_nonneg_left (TensorClip.clip_union f τ) hd
    _ ≤ ∑ _c : Option (Fin p),
        16 * (Babai.energy f - Babai.pairing f (w.act f)) := by
      rw [mul_sum]
      exact sum_le_sum fun c _ => hface c
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

/-- The two moving laws together pay eight times the Dirichlet form. -/
theorem clip_sharp
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = ((LazyDefect.mix S R μ).ex f +
      (LazyDefect.mix S R μ).ex (fun h => f h⁻¹))/2)
    (hd : 0 < d) (hp : p ≤ n)
    (hτ : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ τ)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1) :
    Babai.energy (f - clip f τ) ≤ (2*((p:ℝ)+1)/d) *
      ((words S R).ex (dev f) + μ.mean (dev f)) := by
  rw [LazyDefect.defect (S:=S) (R:=R) (μ:=μ) (w:=w) (v:=v) wait step f,
      div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm _ d]
  exact (clip_form prev hd.le hp hτ f hf).trans_eq (by ring)

/-- The form used in the fixed-degree induction, with the common constant
100 so that the tensor estimates can take this bound directly. -/
theorem clip_loss
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = ((LazyDefect.mix S R μ).ex f +
      (LazyDefect.mix S R μ).ex (fun h => f h⁻¹))/2)
    (hd : 0 < d) (hp : p ≤ n)
    (hratio : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n : ℝ)^p)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1) :
    Babai.energy (f - clip f (4 / (n : ℝ)^p)) ≤ (100*((p:ℝ)+1)/d) *
      ((words S R).ex (dev f) + μ.mean (dev f)) := by
  have h := clip_sharp (S:=S) (R:=R) (μ:=μ) (w:=w) (v:=v) prev wait step hd hp hratio f hf
  calc
    _ ≤ 50 * Babai.energy (f - clip f (4 / (n : ℝ)^p)) :=
      le_mul_of_one_le_left (Babai.energy_nonneg _) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 50)).trans_eq (by ring)

end Diameter250.Faster.Independent.SameClip
end
