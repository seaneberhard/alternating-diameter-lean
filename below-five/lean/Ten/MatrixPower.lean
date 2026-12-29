import Ten.ActionPower
import Ten.PermTrace
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Applying the power estimate to a matrix commuting with slot permutations
-/

open Finset Equiv Matrix
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Twist

variable {Ω X H J B : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype X] [DecidableEq X] [Group H] [Fintype H]
    [DecidableEq B] [Fintype B] [Fintype J]
    (π : Perm Ω →* Perm X)

def action : Action (Perm Ω) (EuclideanSpace ℝ X) where
  act := {
    toFun p := move (π p⁻¹)
    map_one' := by rw [inv_one,map_one]; rfl
    map_mul' p q := by rw [_root_.mul_inv_rev,map_mul];rfl }
  orth p := move_orth _
  inverse := inv_conj

theorem matrix_positive (K : Matrix X X ℝ) (hp : K.PosSemidef)
    (hinv : ∀ p x y, K (π p x) (π p y) = K x y) :
    Positive (action π) K.toEuclideanLin := by
  have h := isPositive_toEuclideanLin_iff.mpr hp
  refine ⟨h.isSymmetric,h.inner_nonneg_left,?_⟩
  intro p v
  ext x
  change ∑ y, K (π p⁻¹ x) y * v y = ∑ y, K x y * v (π p⁻¹ y)
  symm
  refine Fintype.sum_equiv (π p⁻¹) _ _ fun y => ?_
  rw [hinv]

theorem matrix_trace (K : Matrix X X ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ X) K.toEuclideanLin = K.trace := by
  rw [toEuclideanLin_eq_toLin_orthonormal,trace_toLin_eq]

theorem twisted_matrix (K : Matrix X X ℝ) (p : Perm Ω) :
    LinearMap.trace ℝ (EuclideanSpace ℝ X) (K.toEuclideanLin * (action π).act p) =
      tw π K p := by
  have e : (action π).act p = ((π p⁻¹).permMatrix ℝ).toEuclideanLin := by
    apply LinearMap.ext
    intro v
    change move (π p⁻¹) v = toLpLin 2 2 ((π p⁻¹).permMatrix ℝ) v
    rw [toLpLin_apply,permMatrix_mulVec]
    rfl
  rw [e]
  change LinearMap.trace ℝ _ ((toLpLin 2 2 K).comp (toLpLin 2 2 _)) = _
  rw [← toLpLin_mul_same,matrix_trace]
  refine sum_congr rfl fun x _ => ?_
  change (K x ᵥ* (π p⁻¹).permMatrix ℝ) x = K x (π p x)
  rw [vecMul_permMatrix,map_inv]
  rfl

theorem matrix_advance {m : ℕ} (hm : 0 < m) (hb : Fintype.card B = m+1)
    (K : Matrix X X ℝ) (hp : K.PosSemidef)
    (hinv : ∀ p x y, K (π p x) (π p y) = K x y) (ι : (B → H) →* Perm Ω)
    (realH : ∀ h : H, ∃ a, a*h*a⁻¹ = h⁻¹)
    (f : J → H) (hall : ∀ h, ∃ b g, g * f b * g⁻¹ = h) :
    (K^(m+1)).trace ≤
      ∑ i : B, ((Fintype.card J : ℝ) +
       (∑ h : H, (tw π (K^m) (ι (slot i h)))^2) / (Fintype.card H : ℝ)) := by
  have realG (x : B → H) : ∃ a, a*x*a⁻¹ = x⁻¹ := by
    choose a ha using fun i => realH (x i)
    exact ⟨a,funext ha⟩
  let A := restrict (action π) ι realG
  have pos := matrix_positive π K hp hinv
  have hs : Positive A K.toEuclideanLin :=
    ⟨pos.sym,pos.nonneg,fun h => pos.comm (ι h)⟩
  have e := advance hs hm hb f hall
  have pow (j : ℕ) : K.toEuclideanLin^j = (K^j).toEuclideanLin := (toLpLin_pow 2 K j).symm
  have act (x : B → H) : A.act x = (action π).act (ι x) := rfl
  simp only [pow,act,matrix_trace,twisted_matrix] at e
  exact e

end Ten.Twist

#print axioms Ten.Twist.matrix_advance
