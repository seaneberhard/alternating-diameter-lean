import Coordinates
import TensorMass
import TensorLines
import TensorCentre
import TensorClip
import TensorRatio

/-!
The first tensor for the repeated-grid argument. At the induction step from
degree p to p+1, pass the unit eigenfunction with zero prefix marginal to
tensor_pass. Clip each excessive line once, at threshold 4/n^p in counting
measure, and extend by zero on repeated indices. Only the auxiliary law
must mix on p-tuples. The ball average is an independent cost.
-/

noncomputable section
open Finset Filter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.TensorPass
open Core Coord

variable {n p : ℕ}

/-- Deletion is orthogonal, including where several excessive lines intersect. -/
lemma clip_partition (f : Tuples n (p+1) → ℝ) (τ : ℝ) :
    Babai.energy (clip f τ) + Babai.energy (f - clip f τ) = Babai.energy f := by
  unfold Babai.energy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.sub_apply, clip]
  split <;> simp

/-- Explicit error tolerance. -/
def allowance (p : ℕ) (ε : ℝ) : ℝ :=
  let D := 30 * ((p : ℝ) + 1)
  min ((1/32) / D) (ε / (3 + 12 * D))

theorem allowance_pos (p : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < allowance p ε := by
  unfold allowance
  dsimp only
  exact lt_min (by positivity) (by positivity)

variable [NeZero n]

/-- A finite estimate, valid whenever the clipping loss is controlled.
The common displacement bound is integrated once against each law. -/
theorem transfer
    (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
    (f : Tuples n (p+1) → ℝ) (X : Arr (Fin p) n) {τ ε : ℝ}
    (hf : Babai.energy f = 1)
    (hd : (words S R).ex (dev f) + μ.mean (dev f) ≤ allowance p ε)
    (hloss : Babai.energy (f - clip f τ) ≤ 30 * ((p:ℝ)+1) * μ.mean (dev f))
    (hmass : mass X = Babai.energy (clip f τ))
    (hcentre : centre X ≤ Babai.energy (f - clip f τ))
    (herr : ∀ a, err X a ≤ 3 * dev f a + 6 * Babai.energy (f - clip f τ)) :
    1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧ (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  let D := 30 * ((p : ℝ) + 1)
  let cost := Babai.energy (f - clip f τ)
  let d := (words S R).ex (dev f) + μ.mean (dev f)
  have hD : 0 < D := by unfold D; positivity
  have hball : 0 ≤ (words S R).ex (dev f) :=
    (words S R).ex_nonneg _ fun _ => sum_nonneg fun _ _ => sq_nonneg _
  have hc : cost ≤ D * d :=
    hloss.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hball) hD.le)
  change d ≤ min ((1/32) / D) (ε / (3 + 12 * D)) at hd
  have hsmall : cost ≤ 1/32 := by
    apply hc.trans
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (le_min_iff.mp hd).1
  refine ⟨?_, hcentre.trans hsmall, ?_⟩
  · rw [hmass]
    have part := clip_partition f τ
    rw [hf] at part
    change Babai.energy (clip f τ) + cost = 1 at part
    linarith only [part, hsmall]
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


/-- Precise finite form of the opening step. -/
theorem tensor_pass_of_ratio
    (hp : 2 ≤ p) (hpn : p+2 ≤ n) (hn : 100 ≤ n)
    (hr : 2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n:ℝ)^p)
    (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
    (f : Tuples n (p+1) → ℝ) {ε : ℝ}
    (hf : Babai.energy f = 1) (hm : μ.Mixes (Tuples n p) (precision n p))
    (h0 : Babai.marginal (Coord.face none) f = 0)
    (hd : (words S R).ex (dev f) + μ.mean (dev f) ≤ allowance p ε) :
    ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
      (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  let τ := 4 / (n:ℝ)^p
  let g := clip f τ
  have hτ : 0 ≤ τ := by unfold τ; positivity
  refine ⟨Coord.tensor g, ?_, ?_⟩
  · have h := TensorLines.tensor_lines g hτ (TensorClip.clip_marginal f hτ)
    have hpow : (n:ℝ)^p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have eq : (n:ℝ)^p * τ = 4 := by
      unfold τ
      rw [mul_comm, div_mul_cancel₀ _ hpow]
    rwa [eq] at h
  · refine transfer S R μ f (Coord.tensor g) (τ := τ) hf hd
      (TensorClip.clip_loss μ f hf hm hpn hp hn hr) (TensorMass.mass_tensor g) ?_ ?_
    · exact (TensorCentre.centre_tensor f g h0).trans_eq (TensorMass.dist_tensor f g)
    · intro a
      have h := TensorCentre.err_change (Coord.tensor f) (Coord.tensor g) a
      rw [TensorMass.err_tensor f, TensorMass.dist_tensor f g] at h
      exact h

/-- Uniform in the generating set, radius and auxiliary law, for fixed p. -/
theorem tensor_pass (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] (S : Finset (A n)) (R : ℝ) {B : Finset (A n)} (μ : Babai.Law B)
        (f : Tuples n (p+1) → ℝ),
      Babai.energy f = 1 →
      μ.Mixes (Tuples n p) (precision n p) →
      Babai.marginal (Coord.face none) f = 0 →
      (words S R).ex (dev f) + μ.mean (dev f) ≤ δ →
      ∃ X : Arr (Fin p) n, lines X 4 ∧ 1/2 ≤ mass X ∧ centre X ≤ 1/32 ∧
        (words S R).ex (err X) + μ.mean (err X) ≤ ε := by
  refine ⟨allowance p ε, allowance_pos p hε, ?_⟩
  filter_upwards [TensorRatio.tuple_ratio p, eventually_ge_atTop (p+2),
    eventually_ge_atTop 100] with n hr hpn hn
  intro _ S R B μ f hf hm h0 hd
  exact tensor_pass_of_ratio hp hpn hn hr S R μ f hf hm h0 hd


end Diameter250.Faster.Independent.TensorPass
end
