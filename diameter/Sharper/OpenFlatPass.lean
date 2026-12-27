import SamePass

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.OpenFlatPass
open Core Coord

/-- The tensor constructed by clipping a unit vector controls the sum of
the relabelling errors for any two permutation laws. -/
theorem tensor_pass_at {n p : ℕ} [NeZero n] {D ε : ℝ} (hD : 0 < D)
    (b V : Law (A n))
    (f : Tuples n (p+1) → ℝ) (hf : Babai.energy f = 1)
    (hloss : Babai.energy (f - clip f (4 / (n:ℝ)^p)) ≤
      D * (b.ex (dev f) + V.ex (dev f)))
    (h0 : Babai.marginal (Coord.face none) f = 0)
    (hd : b.ex (dev f) + V.ex (dev f) ≤ SamePass.allowance D ε) :
    ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
      b.ex (err X) + V.ex (err X) ≤ ε := by
  let τ := 4 / (n:ℝ)^p
  let g := clip f τ
  let X := Coord.tensor g
  let cost := Babai.energy (f - g)
  let d := b.ex (dev f) + V.ex (dev f)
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
    have avg (ν : Law (A n)) : ν.ex (err X) ≤ 3 * ν.ex (dev f) + 6 * cost := by
      apply (ν.ex_mono herr).trans_eq
      rw [Law.ex_add, Law.ex_const_mul, Law.ex_const]
    have pay : d * (3 + 12 * D) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 3 + 12 * D)).mp (le_min_iff.mp hd).2
    unfold d at hc pay
    linarith only [avg b, avg V, hc, pay]

end Diameter250.Faster.Independent.OpenFlatPass
end
