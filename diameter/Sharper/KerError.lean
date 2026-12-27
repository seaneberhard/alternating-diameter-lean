import OpenCore

/-!
In the sparse-column construction let H = ker X τ with τ = n^(β-1).
The estimates below transfer the squared relabelling error of X to the
mean absolute error of H. They hold for the word ball and separately for
the pair law, with no dependence on τ, the number of inputs or n.
-/

noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.KerError
open Diameter250.Faster.Independent.Core

variable {P : Type} [Fintype P] {n : ℕ} [NeZero n]
variable {X : Arr P n} {τ t M : ℝ}

/-- A pointwise version of the bound which remains linear in both masses. -/
lemma coordinate (a b τ : ℝ) (ht : 0 < t) :
    |max 0 (a^2 - τ) - max 0 (b^2 - τ)| ≤
      t / 2 * a^2 + t / 2 * b^2 + (a - b)^2 / t := by
  have cutoff : |max 0 (a^2 - τ) - max 0 (b^2 - τ)| ≤ |a^2 - b^2| := by
    rw [max_comm 0 (a^2 - τ), max_comm 0 (b^2 - τ)]
    apply (abs_max_sub_max_le_abs (a^2 - τ) (b^2 - τ) 0).trans_eq
    congr 1
    ring
  have bound : |t * (a^2 - b^2)| ≤ t^2 / 2 * a^2 + t^2 / 2 * b^2 + (a - b)^2 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (t*a + (a-b)), sq_nonneg (t*b + (a-b))]
    · linarith only [sq_nonneg (t*a - (a-b)), sq_nonneg (t*b - (a-b))]
  rw [abs_mul, abs_of_pos ht] at bound
  apply cutoff.trans
  apply (mul_le_mul_iff_right₀ ht).mp
  exact bound.trans_eq (by field_simp)

/-- The same relabelling permutes all input tuples and all output indices. -/
lemma shift_mass (X : Arr P n) (g : A n) : mass (shift X g) = mass X := by
  let e : Input P n ≃ Input P n := Equiv.arrowCongr (Equiv.refl P) g.val
  calc
    _ = (unif (Input P n)).ex (fun z => ∑ i, X (move g z) i ^ 2) := by
      apply Law.ex_congr
      intro z
      exact Equiv.sum_comp g.val (fun i => X (move g z) i ^ 2)
    _ = mass X := ex_unif_equiv e (fun z => ∑ i, X z i ^ 2)

/-- Two arrays may be compared even when neither is a relabelling of the other. -/
theorem difference (X Y : Arr P n) (τ : ℝ) (ht : 0 < t) :
    (unif (Input P n)).ex (fun z => ∑ i, |ker X τ z i - ker Y τ z i|) ≤
      t / 2 * mass X + t / 2 * mass Y + Core.dist X Y / t := by
  unfold mass Core.dist
  rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_div_const, ← Law.ex_add, ← Law.ex_add]
  refine Law.ex_mono _ fun z => ?_
  rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun i _ => coordinate (X z i) (Y z i) τ ht

/-- The truncation threshold may vary independently of the energy parameter. -/
theorem variation_ker (hM : mass X ≤ M) (ht : 0 < t) (g : A n) :
    variation (ker X τ) g ≤ t * M + err X g / t := by
  have h := difference X (shift X g) τ ht
  rw [shift_mass] at h
  exact h.trans (add_le_add_left
    (show t / 2 * mass X + t / 2 * mass X ≤ t * M by
      linarith only [mul_le_mul_of_nonneg_left hM ht.le]) _)

/-- This averaging step also applies to a conditioned law on words. -/
theorem ex_ker (hM : mass X ≤ M) (ht : 0 < t) (μ : Law (A n)) :
    μ.ex (variation (ker X τ)) ≤ t * M + μ.ex (err X) / t := by
  calc
    _ ≤ μ.ex (fun g => t * M + err X g / t) := μ.ex_mono (variation_ker hM ht)
    _ = _ := by rw [Law.ex_add, Law.ex_const, Law.ex_div_const]

theorem words_ker (hM : mass X ≤ M) (ht : 0 < t) (S : Finset (A n)) (R : ℝ) :
    (words S R).ex (variation (ker X τ)) ≤ t * M + (words S R).ex (err X) / t :=
  ex_ker hM ht (words S R)

theorem law_ker {B : Finset (A n)} (hM : mass X ≤ M) (ht : 0 < t) (μ : Babai.Law B) :
    μ.mean (variation (ker X τ)) ≤ t * M + μ.mean (err X) / t := by
  calc
    _ ≤ μ.mean ((fun _ => t * M) + t⁻¹ • err X) := by
      apply μ.mono
      intro g _
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using
        variation_ker (τ := τ) hM ht g
    _ = _ := by rw [map_add, μ.const, map_smul, smul_eq_mul, div_eq_inv_mul]

/-- Optimise the linear inequality without dividing by the error, which may vanish. -/
lemma optimize {V E : ℝ} (hM : 0 < M) (h : ∀ t : ℝ, 0 < t → V ≤ t * M + E / t) :
    V ≤ 2 * Real.sqrt (M * E) := by
  rcases le_or_gt V 0 with hv | hv
  · exact hv.trans (by positivity)
  have ht : 0 < V / (2*M) := by positivity
  have a := h _ ht
  rw [show V / (2*M) * M = V / 2 by field_simp] at a
  have d := (le_div_iff₀ ht).mp (show V / 2 ≤ E / (V / (2*M)) by linarith only [a])
  rw [← mul_div_assoc] at d
  have b := (div_le_iff₀ (by positivity : 0 < 2*M)).mp d
  have sq : (V / 2)^2 ≤ M * E := by linarith only [b]
  linarith only [Real.le_sqrt_of_sq_le sq]

theorem words_ker_sqrt (hM : mass X ≤ M) (hp : 0 < M) (S : Finset (A n)) (R : ℝ) :
    (words S R).ex (variation (ker X τ)) ≤ 2 * Real.sqrt (M * (words S R).ex (err X)) :=
  optimize hp (fun _ ht => words_ker hM ht S R)

theorem law_ker_sqrt {B : Finset (A n)} (hM : mass X ≤ M) (hp : 0 < M) (μ : Babai.Law B) :
    μ.mean (variation (ker X τ)) ≤ 2 * Real.sqrt (M * μ.mean (err X)) :=
  optimize hp (fun _ ht => law_ker hM ht μ)


end Diameter250.Faster.Independent.KerError
end
