import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Pi

/-!
# Trace on a sum of invariant spaces

Only a linear equivalence with the product is used. Orthogonality of the
images of the spaces is unnecessary.
-/

open Finset Module
open scoped Classical
noncomputable section
namespace Ten.Harmonic

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
   [Fintype ι] [DecidableEq ι] (W : ι → Type*) [∀ i, AddCommGroup (W i)]
   [∀ i, Module ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
   (e : (∀ i, W i) ≃ₗ[ℝ] V)
   (A : End ℝ V) (B : ∀ i, End ℝ (W i))
   (h : ∀ i (u : W i), A (e (Pi.single i u)) = e (Pi.single i (B i u)))

include h in
theorem trace_over (k : ℕ) :
    LinearMap.trace ℝ V (A^k) = ∑ i, LinearMap.trace ℝ (W i) ((B i)^k) := by
  let f (i : ι) := e.toLinearMap.comp (LinearMap.single ℝ W i)
  let p (i : ι) := (LinearMap.proj i).comp e.symm.toLinearMap
  have pow (i) (u : W i) : (A^k) (f i u) = f i (((B i)^k) u) := by
    induction k with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      exact h _ _
  have eq : A^k = ∑ i, (f i).comp ((p i).comp (A^k)) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    change (A^k) v = ∑ i, e (Pi.single i ((e.symm ((A^k) v)) i))
    rw [← map_sum,LinearMap.sum_single_apply,LinearEquiv.apply_symm_apply]
  rw [eq,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  congr 1
  apply LinearMap.ext
  intro u
  change p i ((A^k) (f i u)) = _
  rw [pow]
  change e.symm (e (Pi.single i (((B i)^k) u))) i = _
  rw [LinearEquiv.symm_apply_apply,Pi.single_eq_same]

end Ten.Harmonic

#print axioms Ten.Harmonic.trace_over
