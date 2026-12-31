import Ten.TupleKernel
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Products of independent label permutations

Powers of the order-r tuple matrix are the matrices of words of the
same length at every tuple level. Permutations may repeat in the list
and weights need not be equal.
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Twist

variable {I X : Type*} (Ω : Type*)

def post (X : Type*) : Perm X →* Perm (Ω ↪ X) where
  toFun g := {
    toFun x := x.trans g.toEmbedding
    invFun x := x.trans g.symm.toEmbedding
    left_inv := fun x => Function.Embedding.ext (fun i => g.symm_apply_apply (x i))
    right_inv := fun x => Function.Embedding.ext (fun i => g.apply_symm_apply (x i)) }
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Fintype X] [Fintype Ω]

def matRep (X : Type*) [Fintype X] : Perm X →* Matrix (Ω ↪ X) (Ω ↪ X) ℝ :=
  (permMatrixHom (R:=ℝ)).comp (post Ω X)

theorem matRep_apply (g : Perm X) (x y : Ω ↪ X) :
    matRep Ω X g x y = if ∀ a, x a = g (y a) then 1 else 0 := by
  change ((post Ω X g)⁻¹).permMatrix ℝ x y = _
  have e : ((post Ω X g)⁻¹) x = y ↔ ∀ a, x a = g (y a) := by
    rw [Perm.inv_def,Equiv.symm_apply_eq]
    exact ⟨fun h a => congrArg (fun v : Ω ↪ X => v a) h,fun h => Function.Embedding.ext h⟩
  simp only [← e]
  simp [Perm.permMatrix,PEquiv.toMatrix,Equiv.toPEquiv_apply,eq_comm]

variable (w : I → ℝ) (g : I → Perm X)

def wordWeight (m : ℕ) (v : Fin m → I) := ∏ a, w (v a)
def wordAction (m : ℕ) (v : Fin m → I) := (List.ofFn (fun a => g (v a))).prod

theorem word_nonneg (hw : ∀ i, 0 ≤ w i) (m : ℕ) (v : Fin m → I) :
    0 ≤ wordWeight w m v := prod_nonneg fun _ _ => hw _

variable [Fintype I]

theorem matrix_sum :
    matrix Ω w g = ∑ i, w i • matRep Ω X (g i) := by
  ext x y
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply,matRep_apply]
  simp

theorem word_power [DecidableEq Ω] (m : ℕ) :
    (matrix Ω w g)^m = matrix Ω (wordWeight w m) (wordAction g m) := by
  induction m with
  | zero =>
    rw [pow_zero,matrix_sum]
    simp [wordWeight,wordAction]
  | succ m ih =>
    rw [pow_succ',ih,matrix_sum,matrix_sum,matrix_sum,sum_mul]
    symm
    let e : I × (Fin m → I) ≃ (Fin (m+1) → I) := Fin.consEquiv (fun _ => I)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have ew : wordWeight w (m+1) (e (i,v)) = w i * wordWeight w m v := by
      simp [wordWeight, Fin.prod_univ_succ,e,Fin.consEquiv_apply]
    have eg : wordAction g (m+1) (e (i,v)) = g i * wordAction g m v := by
      simp [wordAction,List.ofFn_succ,e,Fin.consEquiv_apply]
    rw [ew,eg,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

end Ten.Twist

#print axioms Ten.Twist.word_power
