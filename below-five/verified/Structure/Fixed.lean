import Structure.Relative
import Structure.Radii

/-!
# First movement, including an orbit of blocks

The subgroup H may be a point stabilizer in any action. The second
form fixes a set of letters pointwise, so the same argument applies
to every block without a choice of representatives.
-/
open Equiv Finset Ten.LocalBreak
open scoped Classical
noncomputable section
namespace ShortNormal

variable {G : Type*} [Group G] {W : Set G} {a : G} {h : ℕ}

theorem firstMovement (H : Subgroup G)
    (closed : Subgroup.closure (orbit W {a}) = stage W {a} h)
    (near : ∀ u, Path W h u → u*a*u⁻¹ ∈ H) :
    ∀ u ∈ Subgroup.closure W, u*a*u⁻¹ ∈ H := by
  have le : Subgroup.closure (orbit W {a}) ≤ H := by
    rw [closed]
    apply (Subgroup.closure_le _).mpr
    intro b hb
    obtain ⟨u,p,rfl⟩ := layer_word hb
    exact near u p
  intro u hu
  exact le (Subgroup.subset_closure ⟨u,hu,a,rfl,rfl⟩)

variable {n : ℕ} {S : Set (A n)} {x : A n}

def fixes (x : A n) (Z : Set (Fin n)) := ∀ z ∈ Z, x.val z = z

def region (S : Set (A n)) (Z : Set (Fin n)) : Set (Fin n) :=
  {z | ∃ u ∈ Subgroup.closure S, ∃ y ∈ Z, u.val y = z}

def around (S : Set (A n)) (Z : Set (Fin n)) (h : ℕ) : Set (Fin n) :=
  {z | ∃ u, Path S h u ∧ ∃ y ∈ Z, u.val y = z}

def pin (z : Fin n) : Subgroup (A n) where
  carrier := {a | a.val z = z}
  one_mem' := rfl
  mul_mem' := by
    intro u v hu hv
    change u.val (v.val z) = z
    rw [show v.val z = z from hv]
    exact hu
  inv_mem' := by
    intro u hu
    change u.val.symm z = z
    rw [Equiv.symm_apply_eq]
    exact Eq.symm hu

theorem pin_conjugate (u a : A n) (z : Fin n) :
    u*a*u⁻¹ ∈ pin z ↔ a.val (u.val.symm z) = u.val.symm z := by
  change u.val (a.val (u.val.symm z)) = z ↔ _
  rw [Equiv.eq_symm_apply]

theorem fixAll (symm : ∀ u ∈ S, u⁻¹ ∈ S)
    (closed : Subgroup.closure (orbit S {x}) = stage S {x} h)
    {Z : Set (Fin n)} (near : fixes x (around S Z h)) : fixes x (region S Z) := by
  rintro _ ⟨v,hv,z,hz,rfl⟩
  have small (u : A n) (hu : Path S h u) : u*x*u⁻¹ ∈ pin z := by
    rw [pin_conjugate]
    exact near _ ⟨_,hu.reverse symm,z,hz,rfl⟩
  have e := firstMovement (pin z) closed small _ ((Subgroup.closure S).inv_mem hv)
  rw [pin_conjugate] at e
  exact e

#print axioms fixAll
end ShortNormal
end

