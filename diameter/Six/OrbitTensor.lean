import Shared.Algebra.Representations.Young.Specht

/-! Irreducible tensor products on disjoint finite factors.
See paper.tex lines 471–479. -/
noncomputable section
open Finset UnitaryRep Matrix

namespace Six.OrbitTensor

variable {J : Type} [Fintype J] [DecidableEq J] {G : J → Type} [∀ j, Group (G j)]
    {U V : J → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]

def tensor (A : ∀ j, UnitaryRep (G j) (U j)) :
    UnitaryRep (∀ j, G j) (∀ j, U j) where
  toFun g := Matrix.of fun x y => ∏ j, A j (g j) (x j) (y j)
  map_one' := by
    ext x y
    simp only [of_apply,Pi.one_apply,map_one,Matrix.one_apply]
    by_cases h : x = y
    · simp [h]
    have : ∃ j, x j ≠ y j := Function.ne_iff.mp h
    obtain ⟨j,hj⟩ := this
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)
  map_mul' := by
    intro g h
    ext x y
    simp only [of_apply,Pi.mul_apply,map_mul,Matrix.mul_apply,← prod_mul_distrib]
    exact Fintype.prod_sum (fun j z => A j (g j) (x j) z * A j (h j) z (y j))
  map_inv' := by
    intro g
    ext x y
    simp only [of_apply,Pi.inv_apply,apply_inv,conjTranspose_apply,star_prod]

theorem character_tensor (A : ∀ j, UnitaryRep (G j) (U j)) (g : ∀ j, G j) :
    (tensor A).character g = ∏ j, (A j).character (g j) := by
  exact (Fintype.prod_sum (fun j z => A j (g j) z z)).symm

variable [∀ j, Fintype (G j)]

theorem mult (A : ∀ j, UnitaryRep (G j) (U j)) (B : ∀ j, UnitaryRep (G j) (V j)) :
    multiplicity (tensor A) (tensor B) = ∏ j, multiplicity (A j) (B j) := by
  rw [← Nat.cast_inj (R:=ℂ),multiplicity_eq, Nat.cast_prod]
  simp only [multiplicity_eq,character_tensor,star_prod,Fintype.card_pi,Nat.cast_prod,
    prod_div_distrib,← prod_mul_distrib]
  rw [Fintype.prod_sum (fun j g => (B j).character g * star ((A j).character g))]

variable {I : J → Type} [∀ j, Fintype (I j)]
  {D : ∀ j, I j → Type} [∀ j i, Fintype (D j i)] [∀ j i, DecidableEq (D j i)]

def combine (φ : ∀ j i, UnitaryRep (G j) (D j i)) (f : ∀ j, I j) :
    UnitaryRep (∀ j, G j) (∀ j, D j (f j)) := tensor (fun j => φ j (f j))

theorem complete (φ : ∀ j i, UnitaryRep (G j) (D j i))
    (h : ∀ j, IsCompleteFamily (φ j)) : IsCompleteFamily (combine φ) := by
  have irr (f : ∀ j, I j) : (combine φ f).IsIrreducible := by
    rw [isIrreducible_iff_multiplicity_self, combine, mult]
    exact prod_eq_one fun j _ => ((h j).isIrreducible (f j)).multiplicity_self
  refine isCompleteFamily_of_sum_card_sq irr ?_ ?_
  · intro f g e
    have one : multiplicity (combine φ f) (combine φ g) = 1 :=
      (multiplicity_congr_left _ e.character_eq).trans (irr g).multiplicity_self
    rw [combine,combine,mult] at one
    funext j
    apply (h j).eq_of_equivalent
    by_contra e'
    have z := ((h j).isIrreducible (f j)).multiplicity_eq_zero ((h j).isIrreducible (g j)) e'
    exact zero_ne_one ((prod_eq_zero (mem_univ j) z).symm.trans one)
  · simp only [Fintype.card_pi,← prod_pow]
    rw [← Fintype.prod_sum (fun j i => Fintype.card (D j i) ^ 2)]
    exact prod_congr rfl fun j _ => (h j).sum_card_sq

end Six.OrbitTensor
