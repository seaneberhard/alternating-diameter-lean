import Ten.PullRows
import Ten.TupleKernel
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Operators on rows

The weighted operator on tuple functions is the permutation matrix
operator in coordinates. It respects the harmonic subspace and commutes
with restriction on tuples.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {I X K : Type*} [Fintype K] (w : K → ℝ) (g : K → Perm X)

def op (I : Type*) : Module.End ℝ (Row I X) where
  toFun f x := ∑ a, w a * f (act (g a).symm x)
  map_add' f h := by
    funext x
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a f := by
    funext x
    change ∑ i, w i * (a * f (act (g i).symm x)) = a * ∑ i, w i * f (act (g i).symm x)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem on_pull (S : Finset I) (u : Row ↥S X) :
    op w g I (pull S u) = pull S (op w g ↥S u) := rfl

variable [Fintype I] [Fintype X]

theorem on_space (I : Type*) [Fintype I] (f : Row I X) (hf : f ∈ space I X) :
    op w g I f ∈ space I X := by
  change Pure f at hf
  intro i u hu
  change ∑ x, (∑ a, w a * f (act (g a).symm x)) * u x = 0
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [← mul_sum,hf.relabel (g a).symm i _ hu,mul_zero]

def piece (I : Type*) [Fintype I] : Module.End ℝ (space I X) :=
  (op w g I).restrict (on_space w g I)

theorem op_matrix :
    op w g I = (Twist.matrix I w g).toLin' := by
  apply LinearMap.ext
  intro f
  funext x
  rw [Matrix.toLin'_apply]
  simp only [Matrix.mulVec,dotProduct,Twist.matrix,Matrix.of_apply,sum_mul]
  change ∑ a, w a * f (act (g a).symm x) = _
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (act (g a).symm x)]
  · have h : ∀ i, x i = g a (act (g a).symm x i) := fun i => ((g a).apply_symm_apply (x i)).symm
    rw [ite_eq_left h]
  · intro y _ ne
    have bad : ¬ ∀ i, x i = g a (y i) :=
      fun eq => ne (Function.Embedding.ext fun i => ((g a).symm_apply_eq.mpr (eq i)).symm)
    rw [ite_eq_right bad,zero_mul]
  · simp

end Ten.Harmonic

#print axioms Ten.Harmonic.op_matrix
