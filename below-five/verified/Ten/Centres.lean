import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open scoped RealInnerProductSpace
/-!
# Recentring a product of random conjugates

All vectors live in a real inner product space. The conjugate average is a
self-adjoint contraction P. v is the mean of the next random image of x.
The signed cost uses a different centre at every insertion. The scalar
comparison is the eigenvalue estimate for a power of the preceding walk.
-/
noncomputable section
namespace Ten.Centres

/-- Keeping both the one-step energy and the squared bias costs no more
than m times the Cayley transform of a positive contraction. -/
theorem scalar (t : ℝ) (ht : 0 ≤ t) (ho : t ≤ 1) (m : ℕ) :
    2 * (1 - t ^ m) + (1 - t ^ m) ^ 2 ≤ 4 * m * ((1 - t) / (1 + t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 4 * (t ^ m) - (1 + t) * (t ^ m)^2 ≤ 4 / (1+t) := by
      have h : 0 < 1+t := by linarith
      rw [le_div_iff₀ h]
      nlinarith [sq_nonneg (2 - (1 + t) * t ^ m)]
    have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ho)
    have eq : (1 - t) * (4 / (1 + t)) = 4 * ((1 - t) / (1 + t)) := by ring
    rw [eq] at h3
    rw [pow_succ, Nat.cast_succ]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cost of going from the base vector x to a specified centre z
with mean vector v, after subtracting twice the squared offset. -/
def cost (x v z : E) : ℝ := ‖x‖^2 + ‖z‖^2 - 2 * ⟪v,z⟫ - 2 * ‖z - x‖^2

def bias (x v : E) : ℝ := 2 * (‖x‖^2 - ⟪v,x⟫) + ‖v - x‖^2

def mid (v z : E) : E := (2 : ℝ)⁻¹ • (v + z)

/-- Base of the backwards induction. -/
theorem start (x v z : E) :
    cost x v z + ‖v - x + (z - x)‖^2 = bias x v := by
  simp only [cost,bias,norm_sub_sq_real,norm_add_sq_real,
    inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm x z]
  ring

/-- Recentring one product, retaining the exact nonnegative remainder. -/
theorem balance (P : E →ₗ[ℝ] E) (symm : ∀ v z, ⟪P v,z⟫ = ⟪P z,v⟫)
    (x v z : E) :
    cost x (P v) z + (‖v-z‖^2 - ⟪P (v-z),v-z⟫) / 2 =
      2 * (‖mid v z‖^2 - ⟪P (mid v z),mid v z⟫ - 2 * ‖mid v z - x‖^2) +
      bias x v := by
  simp only [cost,bias,mid,map_smul,map_sub,map_add,norm_sub_sq_real,
    norm_smul,mul_pow,Real.norm_eq_abs,abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2),
    norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
    inner_sub_right,inner_add_left,inner_add_right]
  rw [symm z v]
  ring

theorem insert (P : E →ₗ[ℝ] E) (symm : ∀ v z, ⟪P v,z⟫ = ⟪P z,v⟫)
    (hP : ∀ a, ⟪P a,a⟫ ≤ ‖a‖^2) (x v z : E) (s : ℝ)
    (h : ‖mid v z‖^2 - ⟪P (mid v z),mid v z⟫ ≤ s + 2 * ‖mid v z - x‖^2) :
    cost x (P v) z ≤ 2 * s + bias x v := by
  linarith [balance P symm x v z, hP (v-z)]

end Ten.Centres

#print axioms Ten.Centres.scalar
#print axioms Ten.Centres.start
#print axioms Ten.Centres.balance
#print axioms Ten.Centres.insert
