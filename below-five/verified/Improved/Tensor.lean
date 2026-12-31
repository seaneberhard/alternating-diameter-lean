import GroupDiameter.Halves

/-!
# Joint character decompositions

We need to count irreducible summands, with multiplicities, after
restricting a representation to one of many disjoint blocks of places.
The product group keeps the different block dimensions visible.
-/

noncomputable section
open Finset UnitaryRep
namespace Diameter250.Parts
variable {I G J : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G] [Fintype J]
    {d : J → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    {φ : ∀ j, UnitaryRep G (d j)}

def slot (i : I) : (I → G) →* G where
  toFun g := g i
  map_mul' _ _ := rfl
  map_one' := rfl

omit [Fintype I] [Fintype J] [Fintype G] [DecidableEq I] in
lemma tensor_character (φ : ∀ j, UnitaryRep G (d j)) (a : I → J) (U : Finset I) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (π : UnitaryRep (I → G) X),
      ∀ g, π.character g = ∏ i ∈ U, (φ (a i)).character (g i) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,inferInstance,trivial (I → G),by simp⟩
  | @insert i U hi ih =>
    obtain ⟨X,_,_,π,c⟩ := ih
    refine ⟨d (a i) × X,inferInstance,inferInstance,((φ (a i)).comp (slot i)).tensor π,?_⟩
    intro g
    rw [character_tensor,character_comp,c,prod_insert hi]
    rfl

omit [DecidableEq I] [Fintype J] [Fintype G] in
lemma product_dimension {X : Type} [Fintype X] [DecidableEq X] (π : UnitaryRep (I → G) X)
    (a : I → J) (c : ∀ g, π.character g = ∏ i, (φ (a i)).character (g i)) :
    Fintype.card X = ∏ i, Fintype.card (d (a i)) := by
  have y := c 1
  simp only [Pi.one_apply, character_one] at y
  exact_mod_cast y

omit [Fintype J] in
lemma product_mult {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (π : UnitaryRep (I → G) X) (ρ : UnitaryRep (I → G) Y)
    (a b : I → J) (c : ∀ g, π.character g = ∏ i, (φ (a i)).character (g i))
    (f : ∀ g, ρ.character g = ∏ i, (φ (b i)).character (g i)) :
    multiplicity π ρ = ∏ i, multiplicity (φ (a i)) (φ (b i)) := by
  rw [←Nat.cast_inj (R:=ℂ),multiplicity_eq,Nat.cast_prod]
  simp only [multiplicity_eq,Fintype.card_fun,Nat.cast_pow,c,f,star_prod,←prod_mul_distrib,
    prod_div_distrib,prod_const,card_univ]
  rw [Fintype.prod_sum]

omit [DecidableEq I] in
lemma prod_card (φ : ∀ j, UnitaryRep G (d j)) (h : IsCompleteFamily φ) (K : Type)
    [Fintype K] [DecidableEq K] :
    ∑ a : K → J, (∏ i, Fintype.card (d (a i)))^2 = Fintype.card (K → G) := by
  simp only [←Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : K) j => Fintype.card (d j)^2)]
  simp [h.sum_card_sq]

theorem joint (φ : ∀ j, UnitaryRep G (d j)) (h : IsCompleteFamily φ) (K : Type)
    [Fintype K] [DecidableEq K] :
    ∃ (e : (K → J) → Type) (_ : ∀ a, Fintype (e a)) (_ : ∀ a, DecidableEq (e a))
      (ψ : ∀ a, UnitaryRep (K → G) (e a)), IsCompleteFamily ψ ∧
        (∀ a g, (ψ a).character g = ∏ i, (φ (a i)).character (g i)) ∧
        (∀ a, Fintype.card (e a) = ∏ i, Fintype.card (d (a i))) := by
  choose e card eq ψ ch using fun a : K → J => tensor_character φ a univ
  have size := fun a => product_dimension (φ:=φ) (ψ a) a (ch a)
  refine ⟨e,card,eq,ψ,?_,ch,size⟩
  have mult := fun a b => product_mult (φ:=φ) (ψ a) (ψ b) a b (ch a) (ch b)
  have irr (a) : (ψ a).IsIrreducible := by
    rw [isIrreducible_iff_multiplicity_self,mult]
    exact prod_eq_one fun i _ => (h.isIrreducible _).multiplicity_self
  refine isCompleteFamily_of_sum_card_sq irr ?_ ?_
  · intro a b equiv
    have one := (multiplicity_congr_right (ψ a) equiv.character_eq).symm.trans (irr a).multiplicity_self
    rw [mult] at one
    funext i
    by_contra ne
    have z := (h.isIrreducible (a i)).multiplicity_eq_zero (h.isIrreducible (b i))
      (mt (h.eq_of_equivalent _ _) ne)
    exact one_ne_zero (one.symm.trans (prod_eq_zero (mem_univ i) z))
  · simp only [size]
    exact prod_card φ h K

end Diameter250.Parts
