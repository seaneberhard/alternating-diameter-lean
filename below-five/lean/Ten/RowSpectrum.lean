import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Power sums of an invariant subspace

A finite-dimensional operator intertwined injectively into a positive
operator has the power traces of a list of nonnegative real numbers.
No inner product on the source is required.
-/

open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Harmonic

variable {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def PowerSums (T : End ℝ V) : Prop :=
  ∃ (d : ℕ) (a : Fin d → ℝ), (∀ i, 0 ≤ a i) ∧
    ∀ k : ℕ, LinearMap.trace ℝ V (T^k) = ∑ i, (a i)^k

theorem symmetric_sums {T : End ℝ E} (h : T.IsSymmetric)
    (p : ∀ x, 0 ≤ ⟪T x,x⟫) : PowerSums T := by
  let b := h.eigenvectorBasis rfl
  let a := h.eigenvalues rfl
  have eig (i) : T (b i) = a i • b i := h.apply_eigenvectorBasis rfl i
  refine ⟨finrank ℝ E,a,?_,?_⟩
  · intro i
    have he := p (b i)
    rw [eig,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1 i,
       one_pow,mul_one] at he
    exact he
  · intro k
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine sum_congr rfl fun i _ => ?_
    have e (j : ℕ) : (T^j) (b i) = a i ^ j • b i := by
      induction j with
      | zero => rw [pow_zero,pow_zero,one_smul];rfl
      | succ j ih =>
        rw [pow_succ',mul_apply_eq_comp,ih,map_smul,eig,smul_smul,pow_succ]
    rw [e,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.1 i,
      one_pow,mul_one]

theorem restrict_sums {A : End ℝ E} (hp : A.IsPositive) (T : End ℝ V)
    (J : V →ₗ[ℝ] E) (hi : Function.Injective J)
    (h : ∀ v, J (T v) = A (J v)) : PowerSums T := by
  let e := LinearEquiv.ofInjective J hi
  let B := e.conjAlgEquiv ℝ T
  have lift (x : LinearMap.range J) : (B x).val = A x.val := by
    change J (T (e.symm x)) = _
    rw [h]
    exact congrArg A (congrArg Subtype.val (e.apply_symm_apply x))
  have symm : B.IsSymmetric := by
    intro x y
    change ⟪(B x).val,y.val⟫ = ⟪x.val,(B y).val⟫
    rw [lift,lift]
    exact hp.isSymmetric x.val y.val
  have pos (x : LinearMap.range J) : 0 ≤ ⟪B x,x⟫ := by
    change 0 ≤ ⟪(B x).val,x.val⟫
    rw [lift]
    exact hp.inner_nonneg_left x.val
  obtain ⟨d,a,ha,he⟩ := symmetric_sums symm pos
  refine ⟨d,a,ha,fun k => ?_⟩
  rw [← he]
  unfold B
  rw [← map_pow,LinearMap.trace_map]

end Ten.Harmonic

#print axioms Ten.Harmonic.restrict_sums
