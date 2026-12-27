import OpenCore
import JoinMeans
import JoinBounds

/-!
# Mass after feeding one tensor output into another input

In the sparse case of the repeated-grid proof, take H = ker X τ and
feed the output of the first copy into input c of the second. The joint
array is nonnegative, so the square root has exactly its total weight.
For the resulting mass, centring the second marginal at A/2 saves a
factor of two in the error controlled by the first marginal.
-/

noncomputable section
open Real Finset
namespace Diameter250.Faster.Independent.JoinMass
open Diameter250.Faster.Independent.Core
open JoinMeans JoinBounds

/-- An expectation estimate with an arbitrary bounded second factor. -/
theorem product_error {I : Type*} (μ : Law I) (u v : I → ℝ)
    {m A : ℝ} (hu : μ.ex u = m) (hv : μ.ex v = m)
    (hv₀ : ∀ i, 0 ≤ v i) (hv₁ : ∀ i, v i ≤ A) :
    |μ.ex (fun i => u i * v i) - m^2| ≤
      (A / 2) * μ.ex (fun i => |u i - m|) := by
  have eq : μ.ex (fun i => (u i - m) * (v i - A / 2)) =
      μ.ex (fun i => u i * v i) - m^2 := by
    calc
      _ = μ.ex (fun i => (u i * v i - m * v i) - (u i - m) * (A / 2)) :=
        μ.ex_congr fun i => by ring
      _ = _ := by
        rw [Law.ex_sub, Law.ex_sub, Law.ex_const_mul, Law.ex_mul_const, Law.ex_sub,
          Law.ex_const, hu, hv]
        ring
  rw [← eq, ← Law.ex_const_mul]
  apply (μ.abs_ex_le _).trans
  apply μ.ex_mono
  intro i
  rw [abs_mul, mul_comm (A / 2)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [hv₀ i, hv₁ i]

section
variable {P : Type} {n : ℕ}

theorem shift_ker (X : Arr P n) (τ : ℝ) (g : Babai.Alt.A n) :
    shift (ker X τ) g = ker (shift X g) τ := rfl

theorem shifted_ker_pos (X : Arr P n) (τ : ℝ) (g : Babai.Alt.A n)
    (z : Input P n) (i : Fin n) : 0 ≤ shift (ker X τ) g z i :=
  ker_nonneg X τ _ _

variable [DecidableEq P]

theorem joint_ker_nonneg (c : P) (X : Arr P n) (τ : ℝ)
    (z : Input (Branch c) n) (i : Fin n) : 0 ≤ joint c (ker X τ) z i :=
  sum_nonneg fun _ _ => mul_nonneg (ker_nonneg X τ _ _) (ker_nonneg X τ _ _)

theorem more_sq (c : P) (X : Arr P n) (τ : ℝ)
    (z : Input (Branch c) n) (i : Fin n) :
    more c X τ z i ^ 2 = joint c (ker X τ) z i :=
  sq_sqrt (joint_ker_nonneg c X τ z i)

variable [Fintype P] [NeZero n]

theorem mass_more (c : P) (X : Arr P n) (τ : ℝ) :
    mass (more c X τ) = weight (joint c (ker X τ)) := by
  simp only [mass, weight, more_sq]

variable {X : Arr P n} {A τ : ℝ}

/-- A two-sided version, using just the variation of the first marginal. -/
theorem mass_error (c : P) (hl : lines X A) (ht : 0 < τ) :
    |mass (more c X τ) - weight (ker X τ)^2| ≤
      (A / 2) * (unif (Fin n)).ex (fun a => |left (ker X τ) a - weight (ker X τ)|) := by
  rw [mass_more, weight_joint]
  exact product_error _ _ _ (ex_left _) (ex_right c _)
    (right_nonneg c X τ) (right_le c hl ht)

/-- The lower bound used to iterate the construction in the sparse case. -/
theorem weight_sq_le (c : P) (hl : lines X A) (ht : 0 < τ) (ha : 0 ≤ A) :
    weight (ker X τ)^2 ≤ mass (more c X τ) +
      A * (unif (Fin n)).ex (fun a => |left (ker X τ) a - weight (ker X τ)|) := by
  have h := (abs_le.mp (mass_error c hl ht)).1
  have hg := mul_le_mul_of_nonneg_right (half_le_self ha)
    ((unif (Fin n)).ex_nonneg (fun a => |left (ker X τ) a - weight (ker X τ)|)
      (fun _ => abs_nonneg _))
  linarith only [h, hg]

/-- The bound keeps the actual first mass if it is smaller than A. -/
theorem mass_more_le_weight (c : P) (hl : lines X A) (ht : 0 < τ) :
    mass (more c X τ) ≤ A * weight (ker X τ) := by
  rw [mass_more, weight_joint, ← ex_left (ker X τ), ← Law.ex_const_mul]
  apply Law.ex_mono
  intro a
  rw [mul_comm A]
  exact mul_le_mul_of_nonneg_left (right_le c hl ht a) (left_nonneg X τ a)

theorem mass_more_le (c : P) (hl : lines X A) (ht : 0 < τ) (ha : 0 ≤ A) :
    mass (more c X τ) ≤ A^2 := by
  rw [sq]
  exact (mass_more_le_weight c hl ht).trans
    (mul_le_mul_of_nonneg_left ((weight_le X ht).trans (mass_le hl)) ha)

end


end Diameter250.Faster.Independent.JoinMass
end
