import Ten.CubeRows
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Detecting harmonic functions by duality

A linear functional on tuples that kills all functions missing one slot
is represented by a harmonic function. If it vanishes also on harmonic
functions it must be zero.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {I X : Type*} [Fintype I] [Fintype X]

def space (I X : Type*) [Fintype I] [Fintype X] : Submodule ℝ (Row I X) where
  carrier := {f | Pure f}
  add_mem' := by
    intro f g hf hg i u hu
    change Pure f at hf
    change Pure g at hg
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hf i u hu,hg i u hu,add_zero]
  zero_mem' := by intro i u _; simp
  smul_mem' := by
    intro a f h i u hu
    change Pure f at h
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,h i u hu,mul_zero]

def test (φ : Row I X →ₗ[ℝ] ℝ) : Row I X :=
  fun y => φ (fun x => if y = x then 1 else 0)

theorem apply_dual (φ : Row I X →ₗ[ℝ] ℝ) (u : Row I X) :
    ∑ y, test φ y * u y = φ u := by
  have h : (∑ y, u y • (fun x => if y = x then 1 else 0 : Row I X)) = u := by
    funext x
    refine Eq.trans (map_sum (LinearMap.proj x : Row I X →ₗ[ℝ] ℝ)
      (fun y => u y • (fun z => if y = z then 1 else 0 : Row I X)) univ) ?_
    simp
  conv => rhs; rw [← h,map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem vanish (φ : Row I X →ₗ[ℝ] ℝ)
    (low : ∀ (i : I) u, Ignores i u → φ u = 0)
    (high : ∀ u, Pure u → φ u = 0) (u : Row I X) : φ u = 0 := by
  have hp : Pure (test φ) := fun i v h => (apply_dual _ _).trans (low i v h)
  have e := (apply_dual φ (test φ)).trans (high _ hp)
  have zero (y : I ↪ X) : test φ y = 0 := by
    have he := single_le_sum (s:=univ) (f:=fun z => test φ z * test φ z)
      (fun z _ => mul_self_nonneg _) (mem_univ y)
    rw [e] at he
    nlinarith
  rw [← apply_dual]
  simp [zero]

end Ten.Harmonic

#print axioms Ten.Harmonic.vanish
