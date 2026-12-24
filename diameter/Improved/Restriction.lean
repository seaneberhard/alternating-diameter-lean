import Improved.Tensor

/-!
# Restricting a product representation to one factor

On the ith factor, a product constituent contributes the product of
all its dimensions except the ith to the total multiplicity.
-/

noncomputable section
open Finset UnitaryRep
namespace Diameter250.Parts
variable {I G J M : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G] [Fintype J]
    [Fintype M] [DecidableEq M] {d : J → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    {φ : ∀ j, UnitaryRep G (d j)}

def axis (G : Type) [Group G] (i : I) : G →* (I → G) := MonoidHom.mulSingle (fun _ => G) i

def others (D : J → ℕ) (a : I → J) (i : I) : ℕ :=
    ∏ j ∈ univ.erase i, D (a j)

def count (φ : ∀ j, UnitaryRep G (d j)) (ρ : UnitaryRep G M) :=
    ∑ j, multiplicity (φ j) ρ

omit [Fintype J] [Fintype G] in
lemma read_axis (φ : ∀ j, UnitaryRep G (d j)) (a : I → J) (i : I) (g : G) :
    ∏ j, (φ (a j)).character (axis G i g j) =
      (others (fun k => Fintype.card (d k)) a i : ℂ) * (φ (a i)).character g := by
  rw [←prod_erase_mul _ _ (mem_univ i), others, Nat.cast_prod]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    rw [axis,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_of_ne (mem_erase.mp hj).1,character_one]
  · rw [axis,MonoidHom.mulSingle_apply,Pi.mulSingle_eq_same]

omit [Fintype G] in
lemma count_single (φ : ∀ j, UnitaryRep G (d j)) (h : IsCompleteFamily φ) (k : J) :
    count φ (φ k) = 1 := by
  classical
  rw [count,sum_eq_single k]
  · exact (h.isIrreducible k).multiplicity_self
  · exact fun j _ ne => (h.isIrreducible j).multiplicity_eq_zero (h.isIrreducible k)
      (mt (h.eq_of_equivalent _ _) ne)
  · exact fun no => False.elim (no (mem_univ k))

lemma count_eq (φ : ∀ j, UnitaryRep G (d j)) (h : IsCompleteFamily φ)
    (ρ : UnitaryRep G M) {A : Type} [Fintype A] (w : A → ℕ) (b : A → J)
    (c : ∀ g, ρ.character g = ∑ a, w a * (φ (b a)).character g) :
    count φ ρ = ∑ a, w a := by
  have comp (j : J) : multiplicity (φ j) ρ = ∑ a, w a * multiplicity (φ j) (φ (b a)) := by
    rw [←Nat.cast_inj (R:=ℂ),multiplicity_eq,Nat.cast_sum]
    simp only [Nat.cast_mul,multiplicity_eq,c,Finset.sum_mul,mul_assoc,←mul_div_assoc]
    rw [sum_comm]
    simp only [← Finset.mul_sum,← Finset.sum_div]
  unfold count
  simp only [comp]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  change w a * count φ (φ (b a)) = w a
  rw [count_single φ h,mul_one]

theorem weights (φ : ∀ j, UnitaryRep G (d j)) (h : IsCompleteFamily φ)
    (ρ : UnitaryRep (I → G) M) :
    ∃ w : (I → J) → ℕ,
      (Fintype.card M = ∑ a, w a * ∏ i, Fintype.card (d (a i))) ∧
      ∀ i, count φ (ρ.comp (axis G i)) =
        ∑ a, w a * others (fun k => Fintype.card (d k)) a i := by
  obtain ⟨e,_,_,ψ,f,ch,dim⟩ := joint φ h I
  refine ⟨fun a => multiplicity (ψ a) ρ,?_,?_⟩
  · simpa only [dim] using f.card_eq_sum ρ
  intro i
  refine count_eq φ h _ _ (fun a => a i) ?_
  intro g
  rw [character_comp,f.character_eq_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [ch,read_axis, Nat.cast_mul,mul_assoc]

end Diameter250.Parts
