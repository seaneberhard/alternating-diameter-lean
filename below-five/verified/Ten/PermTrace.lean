import Ten.Chains
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Permutation traces of Gram matrices as central coefficients

We use copies indexed by the slot group, so no equivariant choice of
Gram factorization is needed. The matrix need only be invariant under
the slot action. Its distribution on letters may be entirely noncentral.
-/

open Finset Equiv
open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Twist

variable {Ω X A : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype X] [Fintype A]

theorem inv_conj (p : Perm Ω) : ∃ g, g * p * g⁻¹ = p⁻¹ := by
  exact isConj_iff.mp (Perm.isConj_of_cycleType_eq p.cycleType_inv.symm)

def move (p : Perm A) : Module.End ℝ (EuclideanSpace ℝ A) where
  toFun x := WithLp.toLp 2 (fun a => x (p a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem move_orth (p : Perm A) (x y : EuclideanSpace ℝ A) :
    ⟪move p x,move p y⟫ = ⟪x,y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  exact Fintype.sum_equiv p _ _ (fun _ => rfl)

abbrev Space (Ω X : Type*) [Fintype Ω] [DecidableEq Ω] [Fintype X] :=
  EuclideanSpace ℝ (Perm Ω × X × X)

def regular (Ω X : Type*) [Fintype Ω] [DecidableEq Ω] [Fintype X] :
    Action (Perm Ω) (Space Ω X) where
  act := {
    toFun := fun g => move (prodCongr (Equiv.mulRight g) (Equiv.refl (X × X)))
    map_one' := by
      ext x a
      change x (a.1 * 1, a.2) = x a
      rw [mul_one]
    map_mul' := by
      intro g h
      ext x a
      change x (a.1 * (g*h), a.2) = x (a.1*g*h,a.2)
      rw [mul_assoc] }
  orth _ := move_orth _
  inverse := inv_conj

variable (π : Perm Ω →* Perm X)

def slots : Mirror (regular Ω X) where
  right g := move (prodCongr (Equiv.refl (Perm Ω)) (prodCongr (π g) (Equiv.refl X)))
  orth _ := move_orth _
  comm _ _ _ := rfl

def vec (Y : X → X → ℝ) : Space Ω X :=
  WithLp.toLp 2 (fun a => Y a.2.2 (π a.1 a.2.1))

theorem vec_central (Y : X → X → ℝ) : (slots π).Central (vec π Y) := by
  intro h
  ext a
  change Y a.2.2 (π (a.1*h) a.2.1) = Y a.2.2 (π a.1 (π h a.2.1))
  rw [map_mul, Perm.mul_apply]

def tw (K : X → X → ℝ) (g : Perm Ω) := ∑ x, K x (π g x)

theorem gram (K Y : X → X → ℝ)
    (eq : ∀ x y, ∑ z, Y z x * Y z y = K x y)
    (inv : ∀ g x y, K (π g x) (π g y) = K x y) (g : Perm Ω) :
    (Fintype.card (Perm Ω) : ℝ) * tw π K g =
      ⟪(regular Ω X).act g (vec π Y),vec π Y⟫ := by
  calc
    _ = ∑ _a : Perm Ω, ∑ x, K x (π g x) := by simp [tw]
    _ = _ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
      refine sum_congr rfl fun h _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      change K x (π g x) = ∑ y, Y y (π h x) * star (Y y (π (h*g) x))
      simp only [star_trivial, map_mul, Perm.mul_apply, eq, inv]

end Ten.Twist

#print axioms Ten.Twist.gram
