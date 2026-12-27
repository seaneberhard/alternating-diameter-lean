import TensorPass

/-!
In the induction for a single walk, take D from its Poincaré bound at
degree p and the resulting clipping estimate. The sum of the two defects
pays for deleting the excessive lines. This step preserves the radius and
uses no mixing hypothesis on the auxiliary law at degree p.
-/

noncomputable section
open Finset Filter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.SamePass
open Core Coord

def allowance (D ε : ℝ) : ℝ :=
  min ((1/32) / D) (ε / (3 + 12 * D))

theorem allowance_pos {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < allowance D ε :=
  lt_min (by positivity) (by positivity)

/-- Finite form. Once the deletion cost is known, the tuple count no
longer enters and n need only be positive. -/
theorem tensor_pass_at {n p : ℕ} [NeZero n] {D ε : ℝ} (hD : 0 < D)
    (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1)
    (hloss : Babai.energy (f - clip f (4 / (n:ℝ)^p)) ≤
      D * ((words S R).ex (dev f) + μ.mean (dev f)))
    (h0 : Babai.marginal (Coord.face none) f = 0)
    (hd : (words S R).ex (dev f) + μ.mean (dev f) ≤ allowance D ε) :
    ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
      (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  let τ := 4 / (n:ℝ)^p
  let g := clip f τ
  let X := Coord.tensor g
  let cost := Babai.energy (f - g)
  let d := (words S R).ex (dev f) + μ.mean (dev f)
  have hc : cost ≤ D * d := hloss
  change d ≤ min ((1/32) / D) (ε / (3 + 12 * D)) at hd
  have hsmall : cost ≤ 1/32 := by
    apply hc.trans
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (le_min_iff.mp hd).1
  have hτ : 0 ≤ τ := by unfold τ; positivity
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · have h := TensorLines.tensor_lines g hτ (TensorClip.clip_marginal f hτ)
    have hpow : (n:ℝ)^p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have eq : (n:ℝ)^p * τ = 4 := by
      unfold τ
      rw [mul_comm, div_mul_cancel₀ _ hpow]
    rw [eq] at h
    exact h
  · have part := TensorPass.clip_partition f τ
    rw [hf] at part
    change Babai.energy g + cost = 1 at part
    change 1/2 ≤ mass (Coord.tensor g)
    rw [TensorMass.mass_tensor]
    linarith only [part, hsmall]
  · exact ((TensorCentre.centre_tensor f g h0).trans_eq
      (TensorMass.dist_tensor f g)).trans hsmall
  · have herr (a : A n) : err X a ≤ 3 * dev f a + 6 * cost := by
      have h := TensorCentre.err_change (Coord.tensor f) (Coord.tensor g) a
      rw [TensorMass.err_tensor f, TensorMass.dist_tensor f g] at h
      exact h
    have hb : (words S R).ex (err X) ≤ 3 * (words S R).ex (dev f) + 6 * cost := by
      apply ((words S R).ex_mono herr).trans_eq
      rw [Law.ex_add, Law.ex_const_mul, Law.ex_const]
    have hv : μ.mean (err X) ≤ 3 * μ.mean (dev f) + 6 * cost := by
      calc
        _ ≤ μ.mean (fun a => 3 * dev f a + 6 * cost) := μ.mono fun a _ => herr a
        _ = _ := by rw [μ.mean_add, μ.scale, μ.const]
    have pay : d * (3 + 12 * D) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 3 + 12 * D)).mp (le_min_iff.mp hd).2
    unfold d at hc pay
    linarith only [hb, hv, hc, pay]

/-- Uniform version for the induction starting at degree two. -/
theorem tensor_pass (p : ℕ) (hp : 2 ≤ p) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
        (f : Tuples n (p+1) → ℝ),
      Babai.energy f = 1 →
      Babai.energy (f - clip f (4 / (n:ℝ)^p)) ≤
        D * ((words S R).ex (dev f) + μ.mean (dev f)) →
      Babai.marginal (Coord.face none) f = 0 →
      (words S R).ex (dev f) + μ.mean (dev f) ≤ δ →
      ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
        (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  refine ⟨allowance D ε, allowance_pos hD hε, Eventually.of_forall ?_⟩
  intro n _ S R B μ f hf hloss h0 hd
  exact tensor_pass_at hD S R μ f hf hloss h0 hd

end Diameter250.Faster.Independent.SamePass
end
