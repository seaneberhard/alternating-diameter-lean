import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# A reproducing kernel for a space of functions

All inner products here use counting measure. The diagonal sums to the
dimension. This makes the bound for a transitive space particularly simple.
-/

open Finset Module
open scoped Classical
noncomputable section
namespace Ten.Reproduce

variable {X : Type*} [Fintype X] (W : Submodule ℝ (X → ℝ))

def dotDual : W →ₗ[ℝ] Module.Dual ℝ W where
  toFun f := {
    toFun := fun g => ∑ x, f.val x * g.val x
    map_add' := by intro g h;simp [mul_add,sum_add_distrib]
    map_smul' := by intro a g;simp [mul_sum,mul_left_comm] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro h
    simp [add_mul,sum_add_distrib]
  map_smul' := by
    intro a f
    apply LinearMap.ext
    intro h
    simp [mul_assoc,mul_sum]

theorem dotSurj : Function.Surjective (dotDual W) := by
  have dim : finrank ℝ (Module.Dual ℝ W) = finrank ℝ W := Subspace.dual_finrank_eq
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=dotDual W) dim.symm).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have e : ∑ x, f.val x * f.val x = 0 := congrArg (fun l : Module.Dual ℝ W => l f) hf
  apply Subtype.ext
  funext x
  change f.val x = 0
  have h := single_le_sum (s:=univ) (f:=fun z => f.val z * f.val z)
    (fun z _ => mul_self_nonneg _) (mem_univ x)
  rw [e] at h
  nlinarith only [h]

def row (x : X) : X → ℝ :=
  ((dotSurj W ((LinearMap.proj x).comp W.subtype)).choose).val

theorem rowMem (x : X) : row W x ∈ W :=
  ((dotSurj W ((LinearMap.proj x).comp W.subtype)).choose).property

theorem sample (x : X) {f : X → ℝ} (hf : f ∈ W) :
    ∑ y, row W x y * f y = f x :=
  congrArg (fun l : Module.Dual ℝ W => l ⟨f,hf⟩)
    (dotSurj W ((LinearMap.proj x).comp W.subtype)).choose_spec

theorem swap (x y : X) : row W x y = row W y x := by
  rw [← sample W y (rowMem W x),← sample W x (rowMem W y)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def proj : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
  (Matrix.of (row W)).toLin'

theorem projEval (f : X → ℝ) (x : X) :
    proj W f x = ∑ y, row W x y * f y := rfl

theorem projMem (f : X → ℝ) : proj W f ∈ W := by
  have e : proj W f = ∑ y, f y • row W y := by
    funext x
    rw [projEval]
    refine Eq.trans ?_ (map_sum (LinearMap.proj x : (X → ℝ) →ₗ[ℝ] ℝ) (fun y => f y • row W y) univ).symm
    exact sum_congr rfl fun y _ => (congrArg (· * f y) (swap W _ _)).trans (mul_comm _ _)
  rw [e]
  exact W.sum_mem fun x _ => W.smul_mem _ (rowMem W x)

theorem diag : ∑ x, row W x x = (finrank ℝ W:ℝ) := by
  have h : LinearMap.IsProj W (proj W) :=
    ⟨projMem W,fun _ hx => funext fun i => sample W i hx⟩
  have e := h.trace
  rw [proj,Matrix.trace_toLin'_eq] at e
  exact e

theorem difference (f : X → ℝ) {v : X → ℝ} (hv : v ∈ W) :
    ∑ y, (f y - proj W f y) * v y = 0 := by
  simp only [sub_mul,sum_sub_distrib,projEval,sum_mul]
  apply sub_eq_zero.mpr
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sample W x hv,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [swap W i x]
  ac_rfl

end Ten.Reproduce
end

/-!
## Transitive spaces and their dimension bound
-/

open Finset Module
open scoped Classical
noncomputable section
namespace Ten.Reproduce

variable {X : Type*} [Fintype X] (W : Submodule ℝ (X → ℝ))

def Trans : Prop := ∀ x y : X, ∃ e : Equiv.Perm X, e x = y ∧
  (∀ f ∈ W, f ∘ e ∈ W) ∧ (∀ f ∈ W, f ∘ e.symm ∈ W)

theorem diagonal (h : Trans W) (x y : X) : row W x x = row W y y := by
  obtain ⟨e,ex,up,down⟩ := h x y
  have a := sample W y (down _ (rowMem W x))
  have c := sample W x (up _ (rowMem W y))
  rw [Function.comp_apply,ex] at c
  rw [Function.comp_apply,← ex,e.symm_apply_apply] at a
  refine a.symm.trans (Eq.trans ?_ c)
  refine Fintype.sum_equiv e.symm _ _ fun u => ?_
  simp only [Function.comp_apply,e.apply_symm_apply,ex,mul_comm]

theorem scaled (h : Trans W) (x : X) :
    Fintype.card X * row W x x = (finrank ℝ W:ℝ) := by
  calc
    _ = ∑ _ : X, row W x x := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ = _ := (sum_congr rfl (fun y _ => diagonal W h x y)).trans (diag W)

theorem absRow (h : Trans W) (x y : X) :
    |row W x y| ≤ row W x x := by
  have a := sample W x (rowMem W x)
  have c := sample W y (rowMem W y)
  rw [← diagonal W h x y] at c
  have e := sample W y (rowMem W x)
  have twice : 2 * |row W x y| ≤ row W x x + row W x x := by
    rw [← e,← a]
    calc
      _ ≤ 2 * ∑ z, |row W y z * row W x z| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (∑ z, row W y z * row W y z) + ∑ z, row W x z * row W x z := by
        rw [mul_sum,← sum_add_distrib]
        refine sum_le_sum fun z _ => ?_
        rw [abs_mul]
        nlinarith only [sq_nonneg (|row W y z| - |row W x z|),sq_abs (row W x z),
          sq_abs (row W y z)]
      _ = _ := by rw [c,a]
  linarith only [twice]

theorem upper (h : Trans W) (x y : X) :
    (Fintype.card X:ℝ) * |row W x y| ≤ finrank ℝ W :=
  (mul_le_mul_of_nonneg_left (absRow W h x y) (Nat.cast_nonneg _)).trans_eq (scaled W h x)

theorem bound (h : Trans W) {w : X → ℝ} (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (x : X) :
    (Fintype.card X:ℝ) * |proj W w x| ≤ finrank ℝ W := by
  rw [projEval]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _))
  rw [mul_sum]
  calc
    _ ≤ ∑ y, (finrank ℝ W:ℝ)*w y := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul,abs_of_nonneg (hw _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (upper W h x y) (hw _)
    _ = _ := by rw [← mul_sum,total,mul_one]

end Ten.Reproduce
end

#print axioms Ten.Reproduce.diag
#print axioms Ten.Reproduce.difference
#print axioms Ten.Reproduce.upper
#print axioms Ten.Reproduce.bound
