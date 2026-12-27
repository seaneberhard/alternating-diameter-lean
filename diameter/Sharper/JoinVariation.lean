import OpenCore
import JoinMeans
import JoinBounds

/-!
Relabelling the larger array in the sparse branch of Section 5.

Write H for the positive part of X² - τ and K for its relabelling.
Split HH - KK as (H - K)H + K(H - K), with the joining letter summed
out in each term. The unchanged factors cost the right marginal of H
and the left marginal of K respectively. The estimate therefore needs
only two marginal bounds, which follow from the line bounds for X.
-/
noncomputable section
open Real Finset
namespace Diameter250.Faster.Independent.JoinVariation
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.JoinMeans

variable {P : Type} {n : ℕ}

private lemma sqrt_dist {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (√u - √v)^2 ≤ |u - v| := by
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have t := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg u)
    linarith only [t, sq_sqrt hu, sq_sqrt hv]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have t := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg v)
  linarith only [t, sq_sqrt hu, sq_sqrt hv]

private lemma product_dist (u v w t : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    |u * v - w * t| ≤ |u - w| * v + w * |v - t| := by
  rw [show u * v - w * t = (u - w) * v + w * (v - t) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hw])

variable [DecidableEq P]

private def mixed (c : P) (H K : Arr P n) : Arr (Branch c) n :=
  fun z i => ∑ a, H (z ∘ Sum.inl) a * K (fill c a (z ∘ Sum.inr)) i

private lemma fill_move (c : P) (g : Babai.Alt.A n) (a : Fin n) (y : Input (Rest c) n) :
    fill c (g.val a) (move g y) = move g (fill c a y) := by
  funext i
  by_cases h : i = c <;> simp [move, fill, h]

/-- Relabel the internal letter by the same permutation as all free letters. -/
theorem shift_joint (c : P) (H : Arr P n) (g : Babai.Alt.A n) :
    shift (joint c H) g = joint c (shift H g) := by
  funext z i
  simp only [shift, joint]
  rw [← Equiv.sum_comp g.val (fun a => H (move g z ∘ Sum.inl) a *
    H (fill c a (move g z ∘ Sum.inr)) (g.val i))]
  apply sum_congr rfl
  intro a _
  change H (move g (z ∘ Sum.inl)) (g.val a) *
    H (fill c (g.val a) (move g (z ∘ Sum.inr))) (g.val i) = _
  rw [fill_move]

variable [Fintype P] [NeZero n]

omit [DecidableEq P] in
theorem left_shift (H : Arr P n) (g : Babai.Alt.A n) (a : Fin n) :
    left (shift H g) a = left H (g.val a) := by
  unfold left
  exact congrArg (fun t : ℝ => (n:ℝ) * t)
    (ex_unif_equiv (Equiv.arrowCongr (Equiv.refl P) g.val)
      (fun z : Input P n => H z (g.val a)))

private lemma weight_mixed (c : P) (H K : Arr P n) :
    weight (mixed c H K) = (unif (Fin n)).ex (fun a => left H a * right c K a) := by
  refine Eq.trans ?_ (ex_branch_pair c H (fun a y => ∑ i, K (fill c a y) i))
  unfold weight
  apply Law.ex_congr
  intro z
  simp only [mixed, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Bounds on the two joining marginals may be different. -/
theorem variation_joint (c : P) (H : Arr P n) (g : Babai.Alt.A n) {L R : ℝ}
    (hH : ∀ z i, 0 ≤ H z i) (hl : ∀ a, left H a ≤ L)
    (hr : ∀ a, right c H a ≤ R) :
    variation (joint c H) g ≤ (L + R) * variation H g := by
  let K := shift H g
  let D : Arr P n := fun z i => |H z i - K z i|
  have d₁ (a : Fin n) : 0 ≤ left D a :=
    mul_nonneg (Nat.cast_nonneg _) (Law.ex_nonneg _ _ fun _ => abs_nonneg _)
  have d₂ (a : Fin n) : 0 ≤ right c D a :=
    Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => abs_nonneg _
  calc
    variation (joint c H) g ≤ weight (mixed c D H) + weight (mixed c K D) := by
      unfold variation weight
      rw [shift_joint, ← Law.ex_add]
      apply Law.ex_mono
      intro z
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      unfold joint mixed
      rw [← sum_sub_distrib, ← sum_add_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun a _ => ?_
      exact product_dist _ _ _ _ (hH _ _) (hH _ _)
    _ ≤ (unif (Fin n)).ex (fun a => left D a * R) +
        (unif (Fin n)).ex (fun a => L * right c D a) := by
      rw [weight_mixed, weight_mixed]
      apply add_le_add
      · exact Law.ex_mono _ fun a => mul_le_mul_of_nonneg_left (hr a) (d₁ a)
      · exact Law.ex_mono _ fun a => mul_le_mul_of_nonneg_right
          ((left_shift H g a).le.trans (hl _)) (d₂ a)
    _ = (L + R) * variation H g := by
      rw [Law.ex_mul_const, Law.ex_const_mul, ex_left D, ex_right c D]
      change weight D * R + L * weight D = (L + R) * weight D
      ring

/-- For the square root of the composite kernel the squared error is
bounded by the absolute error of the kernel. No lower bound on its
entries is required. -/
theorem err_more_le_variation (c : P) (X : Arr P n) (τ : ℝ) (g : Babai.Alt.A n) :
    err (more c X τ) g ≤ variation (joint c (ker X τ)) g := by
  have nn (z : Input (Branch c) n) (i : Fin n) : 0 ≤ joint c (ker X τ) z i :=
    sum_nonneg fun _ _ => mul_nonneg (JoinBounds.ker_nonneg _ _ _ _)
      (JoinBounds.ker_nonneg _ _ _ _)
  unfold err Core.dist variation
  refine Law.ex_mono _ fun z => sum_le_sum fun i _ => ?_
  exact sqrt_dist (nn z i) (nn (move g z) (g.val i))

/-- Apply this for each word before averaging over either walk. -/
theorem err_more (c : P) {X : Arr P n} {τ A : ℝ} (hX : lines X A)
    (ht : 0 < τ) (_hA : 0 ≤ A) (g : Babai.Alt.A n) :
    err (more c X τ) g ≤ 2 * A * variation (ker X τ) g := by
  rw [two_mul]
  exact (err_more_le_variation c X τ g).trans
    (variation_joint c _ g (JoinBounds.ker_nonneg X τ)
      (JoinBounds.left_le c hX ht) (JoinBounds.right_le c hX ht))

end Diameter250.Faster.Independent.JoinVariation
end
