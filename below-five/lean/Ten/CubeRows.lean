import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating differences on tuples

A cube is a family of injective tuples in which each slot depends only
on its own bit. The alternating difference kills any function ignoring a
slot. A harmonic function is orthogonal to all such functions.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic

variable {I X : Type*} [Fintype I]

abbrev Row (I X : Type*) := (I ↪ X) → ℝ

def Ignores (i : I) (f : Row I X) : Prop :=
  ∀ x y : I ↪ X, (∀ j, j ≠ i → x j = y j) → f x = f y

def Cube (v : Finset I → I ↪ X) : Prop :=
  ∀ S T i, (i ∈ S ↔ i ∈ T) → v S i = v T i

def alt (F : Finset I → ℝ) : ℝ :=
  ∑ S ∈ (univ : Finset I).powerset, (-1:ℝ)^S.card * F S

def Flat (f : Row I X) := ∀ v, Cube v → alt (fun S => f (v S)) = 0

theorem cancel (i : I) [DecidableEq I] (F : Finset I → ℝ)
    (h : ∀ S, i ∉ S → F (insert i S) = F S) : alt F = 0 := by
  unfold alt
  rw [← insert_erase (mem_univ i),sum_powerset_insert (notMem_erase i univ),
    ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  have hi : i ∉ S := notMem_mono (mem_powerset.mp hS) (notMem_erase i univ)
  rw [h S hi,card_insert_of_notMem hi,pow_succ]
  ring

theorem vanishes {i : I} {f : Row I X} (hi : Ignores i f) : Flat f := by
  intro v hv
  refine cancel i _ fun S _ => hi _ _ fun j hj => hv _ _ j ?_
  simp [hj]

variable [Fintype X]

def Pure (f : Row I X) := ∀ (i : I) (u : Row I X), Ignores i u → ∑ x, f x * u x = 0

theorem Pure.zero_test {f : Row I X} (hp : Pure f) (g : Finset I → Row I X)
    (hg : g ∅ = f) (h : ∀ S, ∀ i ∈ S, Ignores i (g S))
    (van : ∀ x, alt (fun S => g S x) = 0) : f = 0 := by
  have sum : ∑ x, f x * f x = 0 := by
    have e : ∑ x, f x * alt (fun S => g S x) = 0 := by simp [van]
    unfold alt at e
    simp only [mul_sum,mul_left_comm (f _) ((-1:ℝ)^_)] at e
    rw [sum_comm] at e
    simp only [← mul_sum] at e
    rw [sum_eq_single (∅ : Finset I)] at e
    · simpa [hg] using e
    · intro S _ hs
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
      rw [hp i _ (h S i hi),mul_zero]
    · simp
  funext x
  have e := single_le_sum (s:=univ) (f:=fun y => f y * f y)
    (fun y _ => mul_self_nonneg _) (mem_univ x)
  rw [sum] at e
  change f x = 0
  nlinarith

def act (p : Perm X) : Perm (I ↪ X) where
  toFun x := x.trans p.toEmbedding
  invFun x := x.trans p.symm.toEmbedding
  left_inv x := Function.Embedding.ext fun i => p.symm_apply_apply (x i)
  right_inv x := Function.Embedding.ext fun i => p.apply_symm_apply (x i)

theorem Pure.relabel {f : Row I X} (hp : Pure f) (p : Perm X) :
    Pure (fun x => f (act p x)) := by
  intro i u hu
  have he : Ignores i (fun x => u (act p.symm x)) :=
    fun x y h => hu _ _ (fun j hj => congrArg p.symm (h j hj))
  refine Eq.trans ?_ (hp i _ he)
  refine Fintype.sum_equiv (act p) _ _ fun x => ?_
  exact congrArg (fun y => f (act p x) * u y) ((act p).symm_apply_apply x).symm

omit [Fintype X] in
theorem Flat.relabel {f : Row I X} (hp : Flat f) (p : Perm X) :
    Flat (fun x => f (act p x)) := by
  intro v hv
  exact hp (fun S => act p (v S)) (fun S T i e => congrArg p (hv S T i e))

end Ten.Harmonic

#print axioms Ten.Harmonic.Pure.zero_test
