import Ten.ClassKernel
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Simultaneous eigenspaces of conjugacy averages

All symmetric groups and their products have the property that each
element is conjugate to its inverse. Thus the class averages in an
orthogonal action are symmetric, and a real joint decomposition suffices.
-/
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Twist

variable {H : Type*} [Group H] [Fintype H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Action (H E : Type*) [Group H] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : H →* Module.End ℝ E
  orth : ∀ g x y, ⟪act g x, act g y⟫ = ⟪x,y⟫
  inverse : ∀ h : H, ∃ g, g * h * g⁻¹ = h⁻¹

namespace Action

variable (R : Action H E)

omit [Fintype H] in
theorem compose (g h : H) (x : E) : R.act (g*h) x = R.act g (R.act h x) := by
  rw [map_mul]
  rfl

omit [Fintype H] in
theorem adj (g : H) (x y : E) : ⟪R.act g x,y⟫ = ⟪x,R.act g⁻¹ y⟫ := by
  rw [← R.orth g x (R.act g⁻¹ y), ← R.compose g g⁻¹, mul_inv_cancel, map_one]
  rfl

def ave (h : H) : Module.End ℝ E :=
  (Fintype.card H : ℝ)⁻¹ • ∑ a, R.act (a*h*a⁻¹)

theorem formula (h : H) (x : E) :
    R.ave h x = (Fintype.card H : ℝ)⁻¹ • ∑ a, R.act (a*h*a⁻¹) x := by
  simp only [ave, LinearMap.smul_apply, LinearMap.sum_apply]

theorem conj (g h : H) : R.ave (g*h*g⁻¹) = R.ave h := by
  unfold ave
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun a => ?_
  change _ = R.act (a*g*h*(a*g)⁻¹)
  congr 1
  group

theorem sym (h : H) : (R.ave h).IsSymmetric := by
  intro x y
  obtain ⟨g,hg⟩ := R.inverse h
  have hh : R.ave h⁻¹ = R.ave h := by rw [← hg, R.conj]
  conv_rhs => rw [← hh]
  simp only [formula, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum, R.adj,
    mul_inv_rev, inv_inv, mul_assoc]

theorem commute (A : Module.End ℝ E)
    (ha : ∀ g x, R.act g (A x) = A (R.act g x)) (h : H) (x : E) :
    R.ave h (A x) = A (R.ave h x) := by
  simp only [formula, ha, map_smul, map_sum]

theorem central (a h : H) (x : E) : R.ave h (R.act a x) = R.act a (R.ave h x) := by
  simp only [formula, map_smul, map_sum, ← R.compose]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
  change _ = R.act (a*b*h*(a*b)⁻¹*a) x
  congr 2
  group

theorem jointly (g h : H) : Commute (R.ave g) (R.ave h) := by
  apply LinearMap.ext
  intro x
  exact R.commute _ (fun a y => (R.central a h y).symm) g x

def Joint (c : H → ℝ) (x : E) := ∀ h, R.ave h x = c h • x

theorem parts [FiniteDimensional ℝ E] (x : E) :
    ∃ (s : Finset (H → ℝ)) (v : (H → ℝ) → E),
     (∑ c ∈ s, v c) = x ∧ (∀ c ∈ s, R.Joint c (v c)) ∧ ∀ c ∈ s, v c ≠ 0 := by
  classical
  have h := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (R.sym)
    (fun g h _ => R.jointly g h)
  have hx : x ∈ ⨆ c : H → ℝ, ⨅ j, Module.End.eigenspace (R.ave j) (c j) := by rw [h]; trivial
  obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hx
  refine ⟨f.support, f, hs, fun c _ j => ?_, fun c hc => Finsupp.mem_support_iff.mp hc⟩
  exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp (hf c) j)

theorem perp {c d : H → ℝ} {x y : E}
    (hx : R.Joint c x) (hy : R.Joint d y) (hne : c ≠ d) : ⟪x,y⟫ = 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  have he := R.sym a x y
  rw [hx a, hy a, real_inner_smul_left, real_inner_smul_right] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left ha

theorem transform {c : H → ℝ} {x : E} (hx : R.Joint c x)
    (A : Module.End ℝ E) (ha : ∀ g x, R.act g (A x) = A (R.act g x)) :
    R.Joint c (A x) := fun h => by rw [R.commute A ha, hx, map_smul]

theorem shift {c : H → ℝ} {x : E} (hx : R.Joint c x) (a : H) :
    R.Joint c (R.act a x) := fun h => by rw [R.central, hx, map_smul]

end Action
end Ten.Twist

#print axioms Ten.Twist.Action.parts
