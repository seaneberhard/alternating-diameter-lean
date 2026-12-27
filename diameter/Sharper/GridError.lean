import Shared.Probability.Uniform

/-!
# From a tensor defect to the cost of a coupled grid

In §2 take Z = Fin p → Fin n, X = Fin n, B the words, I = Fin p → Fin ℓ,
L = Fin p → Fin ℓ → Fin n.  Take ν uniform, π the conditional resampling
coupling on the letters in the lists, and w constant with sum n^p.
The output cost has precisely the orientation of the permutation b'⁻¹ b
in the trace identity. No independence of the words within π is used.
-/

noncomputable section

open Finset Equiv
namespace Diameter250.Faster.Independent.GridError

variable {B X Z L I : Type*} [Fintype X] [Fintype I]

/-- Counting-norm defect at one input. The output coordinate here is the
original one, before the permutation acts. -/
def err (T : Z → X → ℝ) (a : B → Z → Z) (ρ : B → Perm X) (b : B) (z : Z) : ℝ :=
  ∑ x, (T z x - T (a b z) (ρ b x)) ^ 2

def cost (T : Z → X → ℝ) (z : I → Z) (w : I → ℝ) (h : Perm X) : ℝ :=
  ∑ i, w i * ∑ x, (T (z i) x - T (z i) (h x)) ^ 2

variable (T : Z → X → ℝ) (a : B → Z → Z) (ρ : B → Perm X)

theorem column_bound (z : Z) (b c : B) (eq : a b z = a c z) :
    (∑ x, (T z x - T z (((ρ c)⁻¹ * ρ b) x)) ^ 2) ≤
      2 * err T a ρ b z + 2 * err T a ρ c z := by
  let h := (ρ c)⁻¹ * ρ b
  have reindex : err T a ρ c z =
      ∑ x, (T z (h x) - T (a b z) (ρ b x)) ^ 2 := by
    unfold err
    rw [← Equiv.sum_comp h (fun y => (T z y - T (a c z) (ρ c y)) ^ 2)]
    have he : ∀ x, ρ c (h x) = ρ b x := fun _ => (ρ c).apply_symm_apply _
    simp only [eq, he]
  rw [reindex, err, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  change (T z x - T z (h x)) ^ 2 ≤ _
  nlinarith only [sq_nonneg (T z x + T z (h x) - 2 * T (a b z) (ρ b x))]

/-- With the grid fixed, only the two marginals of the coupling enter. -/
theorem fixed_grid (μ : Law B) (π : Law (B × B)) (z : I → Z) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : π.IsCoupling μ μ)
    (ha : ∀ p ∈ π.support, ∀ i, a p.1 (z i) = a p.2 (z i)) :
    π.ex (fun p => cost T z w ((ρ p.2)⁻¹ * ρ p.1)) ≤
      4 * μ.ex (fun b => ∑ i, w i * err T a ρ b (z i)) := by
  let e (b : B) := ∑ i, w i * err T a ρ b (z i)
  calc
    _ ≤ π.ex (fun p => 2 * e p.1 + 2 * e p.2) := by
      refine π.ex_mono_support fun p hp => ?_
      unfold cost e
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left
        (column_bound T a ρ (z i) p.1 p.2 (ha p hp i)) (hw i)).trans_eq (by ring)
    _ = 4 * μ.ex e := by
      have fst : π.ex (fun p => e p.1) = μ.ex e := congrArg (·.ex e) hc.1
      have snd : π.ex (fun p => e p.2) = μ.ex e := congrArg (·.ex e) hc.2
      rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, fst, snd]
      ring

variable [Fintype Z] [Nonempty Z]

/-- The input law at each index is uniform. Dependence across indices and
dependence of the coupling on all the lists are allowed. -/
theorem grid_exchange (μ : Law B) (ν : Law L) (π : L → Law (B × B))
    (z : L → I → Z) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = Fintype.card Z)
    (hz : ∀ i, ν.map (fun l => z l i) = unif Z)
    (hc : ∀ l, (π l).IsCoupling μ μ)
    (ha : ∀ l, ∀ p ∈ (π l).support, ∀ i, a p.1 (z l i) = a p.2 (z l i)) :
    ν.ex (fun l => (π l).ex (fun p => cost T (z l) w ((ρ p.2)⁻¹ * ρ p.1))) ≤
      4 * μ.ex (fun b => ∑ u, err T a ρ b u) := by
  apply (ν.ex_mono (fun l => fixed_grid T a ρ μ (π l) (z l) w hw (hc l) (ha l))).trans_eq
  rw [ν.ex_const_mul, ν.ex_comm μ (fun l b => ∑ i, w i * err T a ρ b (z l i))]
  apply congrArg (fun r : ℝ => 4 * r)
  refine μ.ex_congr fun b => ?_
  have one (i : I) : ν.ex (fun l => err T a ρ b (z l i)) = (unif Z).ex (err T a ρ b) :=
    congrArg (·.ex (err T a ρ b)) (hz i)
  rw [ν.ex_sum univ (fun i l => w i * err T a ρ b (z l i))]
  simp only [Law.ex_const_mul, one, ← sum_mul, hs]
  exact (sum_eq_card_mul_ex_unif (err T a ρ b)).symm

/-- The marginal required by grid_exchange for the actual Cartesian grid. -/
theorem grid_uniform {P J : Type*} [Finite P] [Finite J]
    [Nonempty X] (i : P → J) :
    (unif (P → J → X)).map (fun l p => l p (i p)) = unif (P → X) := by
  rw [unif_pi (fun _ : P => J → X), unif_pi (fun _ : P => X)]
  rw [← Law.pi_map (A := fun _ : P => J → X) (B := fun _ : P => X) (fun _ : P => unif (J → X)) (fun p l => l (i p))]
  simp only [unif_pi (fun _ : J => X), Law.pi_map_apply]


end Diameter250.Faster.Independent.GridError
