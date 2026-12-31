import Ten.StableRows
import Ten.ProjectionKernel
import Mathlib.LinearAlgebra.Dimension.Constructions
import Ten.HarmonicTrace
import Mathlib.Analysis.Matrix.Order

/-!
# The density bound for a truncated permutation measure

Project a probability law onto the span of the indicators that
prescribe at most b images. The projection is a signed measure.
Its density with respect to uniform measure is bounded by the
dimension of that span.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r : ℕ} {I X : Type*} [Fintype I] [Fintype X]

omit [Fintype X] in
theorem translate (p : Perm X) {v : Perm X → ℝ} (hv : v ∈ visible X b) :
    v ∘ Equiv.mulLeft p ∈ visible X b := by
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    have e : observe a ∘ Equiv.mulLeft p = point a.2.1 (act p.symm a.2.2) := by
      funext g
      have h : act (p*g) a.2.1 = a.2.2 ↔ act g a.2.1 = act p.symm a.2.2 := by
        rw [actProd]
        exact (act p).eq_symm_apply.symm
      change point a.2.1 a.2.2 (p*g) = point a.2.1 (act p.symm a.2.2) g
      simp only [point,h]
    rw [e]
    exact pointMem _ _ (Nat.le_of_lt_succ a.1.isLt)
  | zero => exact (visible X b).zero_mem
  | add _ _ _ _ hu hw => exact (visible X b).add_mem hu hw
  | smul a _ _ hv => exact (visible X b).smul_mem a hv

omit [Fintype X] in
theorem transitive (X : Type*) (b : ℕ) :
    Reproduce.Trans (visible X b) := by
  intro x y
  refine ⟨Equiv.mulLeft (y*x⁻¹),by simp,fun _ h => translate _ h,fun f h => ?_⟩
  exact translate ((y*x⁻¹)⁻¹) h

theorem rank (X : Type*) [Fintype X] [Nonempty X] (b : ℕ) :
    Module.finrank ℝ (visible X b) ≤ (b+1)*(Fintype.card X^b)^2 := by
  refine (finrank_range_le_card (observe (X:=X) (b:=b))).trans ?_
  unfold Query
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Fin (b+1), (Fintype.card X^b)^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.card_prod,sq]
      have e : Fintype.card (Fin i.val ↪ X) ≤ Fintype.card X ^ b := by
        refine le_trans (Fintype.card_le_of_injective (fun x : Fin i.val ↪ X => x.toFun)
          (fun u v h => Function.Embedding.ext (congrFun h))) ?_
        rw [Fintype.card_fun,Fintype.card_fin]
        exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ i.isLt)
      exact Nat.mul_le_mul e e
    _ = _ := by simp

def lo (b : ℕ) (w : Perm X → ℝ) := Reproduce.proj (visible X b) w

theorem loMem (b : ℕ) (w : Perm X → ℝ) : lo b w ∈ visible X b :=
  Reproduce.projMem _ _

theorem loBound [Nonempty X] (b : ℕ) {w : Perm X → ℝ} (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (g : Perm X) :
    (Fintype.card (Perm X):ℝ) * |lo b w g| ≤ ((b:ℝ)+1)*((Fintype.card X:ℝ)^b)^2 := by
  refine (Reproduce.bound _ (transitive X b) hw total g).trans ?_
  exact_mod_cast rank X b

theorem highPoint (w : Perm X → ℝ) (x y : Fin r ↪ X) (h : r ≤ b) :
    ∑ g, (w g - lo b w g) * point x y g = 0 :=
  Reproduce.difference _ _ (pointMem x y h)

end Ten.Reload
end

/-!
## Symmetry of the signed part
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r : ℕ} {I X : Type*} [Fintype I] [Fintype X]

omit [Fintype X] in
theorem pointInv (x y : Fin r ↪ X) : point x y ∘ Equiv.inv (Perm X) = point y x := by
  funext g
  have e : act g⁻¹ x = y ↔ act g y = x :=
    ⟨fun h => by rw [← h];exact (act g).apply_symm_apply x,
      fun h => by rw [← h]; exact (act g).symm_apply_apply y⟩
  simp only [Function.comp_apply,Equiv.inv_apply,point,e]

omit [Fintype X] in
theorem reflect {v : Perm X → ℝ} (hv : v ∈ visible X b) :
    v ∘ Equiv.inv (Perm X) ∈ visible X b := by
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    rw [observe,pointInv]
    exact pointMem _ _ (Nat.le_of_lt_succ a.1.isLt)
  | zero => exact (visible X b).zero_mem
  | add _ _ _ _ hu hw => exact (visible X b).add_mem hu hw
  | smul a _ _ hv => exact (visible X b).smul_mem a hv

theorem reflectRow (b : ℕ) (x y : Perm X) :
    Reproduce.row (visible X b) x⁻¹ y⁻¹ = Reproduce.row (visible X b) x y := by
  let W := visible X b
  have a := Reproduce.sample W y (reflect (Reproduce.rowMem W x⁻¹))
  have c := Reproduce.sample W x⁻¹ (reflect (Reproduce.rowMem W y))
  simp only [Function.comp_apply,Equiv.inv_apply,inv_inv] at a c
  rw [Reproduce.swap W y x] at c
  refine a.symm.trans (Eq.trans ?_ c)
  refine Fintype.sum_equiv (Equiv.inv (Perm X)) _ _ fun g => ?_
  simp only [Equiv.inv_apply,inv_inv,mul_comm]

theorem loInv (b : ℕ) {w : Perm X → ℝ} (h : ∀ x, w x⁻¹ = w x) (x : Perm X) :
    lo b w x⁻¹ = lo b w x := by
  rw [lo,Reproduce.projEval,Reproduce.projEval]
  symm
  refine Fintype.sum_equiv (Equiv.inv (Perm X)) _ _ fun g => ?_
  rw [Equiv.inv_apply,reflectRow,h]

def high (b : ℕ) (w : Perm X → ℝ) := w - lo b w

theorem highInv (b : ℕ) {w : Perm X → ℝ} (h : ∀ x, w x⁻¹ = w x) (x : Perm X) :
    high b w x⁻¹ = high b w x := by
  rw [high,Pi.sub_apply,Pi.sub_apply,h,loInv b h]

end Ten.Reload
end

/-!
## The remaining Fourier mass on ordered tuples

Subtracting the signed low part erases the orders up through b.
It preserves every larger harmonic piece.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r : ℕ} {I X : Type*} [Fintype I] [Fintype X]

omit [Fintype X] in
theorem pointForm (x y : Fin r ↪ X) (g : Perm X) :
    (∀ a, y a = g (x a)) ↔ act g x = y :=
  ⟨fun h => Function.Embedding.ext (fun a => (h a).symm),
    fun h a => (congrArg (fun z : Fin r ↪ X => z a) h).symm⟩

theorem lowVanish (w : Perm X → ℝ) (h : r ≤ b) :
    Twist.matrix (Fin r) (high b w) id = 0 := by
  apply Matrix.ext
  intro y x
  simpa [Twist.matrix,high,pointForm,point] using highPoint w x y h

theorem highPiece (w : Perm X → ℝ) (h : b < r) :
    piece (high b w) id (Fin r) = piece w id (Fin r) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  have e := visibleZero (loMem b w) (show Pure f.val from f.property)
    (by rwa [Fintype.card_fin])
  change op (high b w) id (Fin r) f.val = op w id (Fin r) f.val
  funext x
  have z := congrFun e x
  change (∑ g, lo b w g * f.val (act g.symm x)) = 0 at z
  change (∑ g, (w g - lo b w g) * f.val (act g.symm x)) = ∑ g, w g * f.val (act g.symm x)
  simp only [sub_mul,sum_sub_distrib,z,sub_zero]

theorem lowPiece (w : Perm X → ℝ) (h : r ≤ b) :
    piece (high b w) id (Fin r) = 0 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change op (high b w) id (Fin r) f.val = 0
  rw [op_matrix,lowVanish _ h,map_zero,LinearMap.zero_apply]

theorem highTrace (w : Perm X → ℝ) (b : ℕ) :
    mass (high b w) id (Fin r) 2 = if b < r then mass w id (Fin r) 2 else 0 := by
  unfold mass
  split
  next h => rw [highPiece _ h]
  next h => rw [lowPiece _ (le_of_not_gt h),zero_pow (by decide : 2 ≠ 0),map_zero]

theorem signedSym {w : Perm X → ℝ} (h : ∀ x, w x⁻¹ = w x) (r : ℕ) :
    (Twist.matrix (Fin r) w id).IsSymm := by
  apply Matrix.ext
  intro y x
  simp only [Matrix.transpose_apply,Twist.matrix,Matrix.of_apply,id_eq,pointForm]
  refine Fintype.sum_equiv (Equiv.inv (Perm X)) _ _ fun g => ?_
  have e : act g⁻¹ x = y ↔ act g y = x :=
    ⟨fun e => by rw [← e]; exact (act g).apply_symm_apply x,
      fun e => by rw [← e]; exact (act g).symm_apply_apply y⟩
  simp only [Equiv.inv_apply,e,h]

theorem sumSquares {w : Perm X → ℝ} (h : ∀ x, w x⁻¹ = w x) (r : ℕ) :
    ∑ y, ∑ x, (Twist.matrix (Fin r) w id y x)^2 =
      ((Twist.matrix (Fin r) w id)^2).trace := by
  rw [sq,Matrix.trace]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [sq,(signedSym h r).apply x y]

end Ten.Reload
end

#print axioms Ten.Reload.rank
#print axioms Ten.Reload.loBound
#print axioms Ten.Reload.highPoint
#print axioms Ten.Reload.highInv
#print axioms Ten.Reload.highTrace
#print axioms Ten.Reload.signedSym
#print axioms Ten.Reload.sumSquares
