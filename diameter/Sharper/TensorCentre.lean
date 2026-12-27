import Coordinates

/-!
For the opening gap, take f to be the centred eigenvector with zero prefix
marginal, and g the result of deleting its heavy lines. The loss in squared
norm then controls the constant output direction of the tensor of g. The two
perturbation estimates also work before integrating over either word law.
-/

noncomputable section
open Finset Real Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.TensorCentre
open Core Coord

variable {n p : ℕ}

/-- Zero fill on repeated coordinates preserves the vanishing row sums.
Pushing forward through the underlying function of an embedding also covers
the rows whose prefix contains a repetition. -/
theorem sum_tensor (f : Tuples n (p+1) → ℝ) (hf : Babai.marginal (face none) f = 0)
    (z : Input (Fin p) n) : ∑ i, tensor f z i = 0 := by
  let forget : Tuples n p → Input (Fin p) n := fun t i => t i
  have hraw (i : Fin n) : raw f z i = Babai.marginal flat f (z,i) := by
    simp [raw, Babai.marginal, Babai.bit, ite_mul]
  simp only [Coord.tensor, ← mul_sum, hraw]
  rw [← SplitEigen.fst_sum, Babai.marginal_comp]
  change √((n:ℝ)^p) * Babai.marginal (forget ∘ face none) f z = 0
  rw [← Babai.marginal_comp, hf, Babai.marginal_zero, Pi.zero_apply, mul_zero]

variable [NeZero n] {P : Type} [Fintype P]

/-- Orthogonal projection onto constants costs at most the squared distance
to any row-centred tensor. -/
theorem centre_tensor (f g : Tuples n (p+1) → ℝ) (hf : Babai.marginal (face none) f = 0) :
    centre (tensor g) ≤ Core.dist (tensor f) (tensor g) := by
  unfold centre Core.dist
  refine Law.ex_mono _ fun z => ?_
  have h := Babai.sum_sq_le (fun i => tensor f z i - tensor g z i)
  rw [Fintype.card_fin, Babai.energy, sum_sub_distrib, sum_tensor f hf z, zero_sub, neg_sq] at h
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0:ℝ) < n)).mpr
  exact h.trans_eq (mul_comm _ _)

theorem mass_change (X Y : Arr P n) :
    mass X ≤ 2 * mass Y + 2 * Core.dist X Y := by
  unfold mass Core.dist
  rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun z => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [sq_nonneg (X z i - 2 * Y z i)]

theorem dist_shift (X Y : Arr P n) (a : A n) :
    Core.dist (shift X a) (shift Y a) = Core.dist X Y := by
  let F (z : Input P n) := ∑ i, (X z i - Y z i)^2
  calc
    _ = (unif (Input P n)).ex (fun z => F (move a z)) := by
      refine Law.ex_congr _ fun z => ?_
      exact Equiv.sum_comp a.val (fun i => (X (move a z) i - Y (move a z) i)^2)
    _ = _ := ex_unif_equiv (Equiv.arrowCongr (Equiv.refl P) a.val) F

private lemma three (x y u v : ℝ) :
    (y-v)^2 ≤ 3 * (x-u)^2 + 3 * (x-y)^2 + 3 * (u-v)^2 := by
  linarith only [sq_nonneg ((y-x)-(x-u)), sq_nonneg ((x-u)-(u-v)),
    sq_nonneg ((u-v)-(y-x))]

theorem err_change (X Y : Arr P n) (a : A n) :
    err Y a ≤ 3 * err X a + 6 * Core.dist X Y := by
  calc
    _ ≤ 3 * err X a + 3 * Core.dist X Y + 3 * Core.dist (shift X a) (shift Y a) := by
      unfold err Core.dist
      rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_const_mul,
        ← Law.ex_add, ← Law.ex_add]
      refine Law.ex_mono _ fun z => ?_
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun i _ => three (X z i) (Y z i) (shift X a z i) (shift Y a z i)
    _ = _ := by rw [dist_shift]; ring


end Diameter250.Faster.Independent.TensorCentre
end
