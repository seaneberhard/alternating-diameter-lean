import Maximal.Rows
import Maximal.Reduction

/-!
# A class-two subgroup realizing the abelian section bound

The proof of the minimal counterexample step follows the pairing
in González-Sánchez and Klopsch, Theorem 3.3,
https://arxiv.org/html/1003.6048v1 . We specialize it to the
commutator word. We count zero pairs instead of using duality.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace SparseAction
universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
theorem mass_card (H : Subgroup G) : mass H * Nat.card (⁅H,H⁆ : Subgroup G) = Nat.card H := by
  have h := relIndex_mul_card (⁅H,H⁆ : Subgroup G) H
  rw [inf_of_le_left (commutator_le_self H)] at h
  exact h

theorem mass_le_card (H : Subgroup G) : mass H ≤ Nat.card H := by
  rw [←mass_card H]
  exact Nat.le_mul_of_pos_right _ Nat.card_pos

theorem card_restrict {A B C : Subgroup G} (s : A ≤ B) (t : A ≤ C) :
    Nat.card A ≤ Nat.card (C.subgroupOf B) :=
  (Nat.card_congr (subgroupOfEquivOfLe s).toEquiv).symm.le.trans
    (card_le_of_le (subgroupOf_mono B t))

theorem not_thin (h : Peak G) (z : Thin (third G)) : False := by
  let D := _root_.commutator G
  let C := centralizer (D : Set G)
  have count : Nat.card C * Nat.card D = Nat.card ((center G).subgroupOf D) * Nat.card G :=
    count_rows D (third G) (card_two z.ne) le_rfl z.central z.onto
  have small : C ≠ ⊤ := by
    intro eq
    exact z.ne (commutator_eq_bot_iff_le_centralizer.mpr eq.ge)
  have le : Nat.card (⁅C,C⁆ : Subgroup G) ≤ Nat.card ((center G).subgroupOf D) :=
    card_restrict (commutator_mono le_top le_top) (commutator_centralizer_commutator_le_center G)
  have a : mass C < D.index := h C small
  have less : Nat.card C < D.index * Nat.card ((center G).subgroupOf D) := by
    rw [←mass_card C]
    exact (Nat.mul_lt_mul_of_pos_right a Nat.card_pos).trans_le (Nat.mul_le_mul_left _ le)
  have b := Nat.mul_lt_mul_of_pos_right less (show 0 < Nat.card D from Nat.card_pos)
  rw [count,mul_comm D.index,mul_assoc,index_mul_card] at b
  exact (lt_irrefl _ b)

theorem Peak.central (h : Peak G) : _root_.commutator G ≤ center G := by
  exact commutator_top_left_eq_bot_iff_le_center.mp (induction_peak not_thin h)

theorem class_two (H : Subgroup G) :
    ∃ K : Subgroup G, mass H ≤ Nat.card K ∧ ⁅K,K⁆ ≤ centralizer (K:Set G) := by
  obtain ⟨K,lo,peak⟩ := peak_exists H
  refine ⟨K,lo.trans (mass_le_card K),?_⟩
  rw [←map_subtype_commutator]
  rintro _ ⟨x,hx,rfl⟩
  apply mem_centralizer_iff.mpr
  intro y hy
  exact congrArg K.subtype (mem_center_iff.mp (peak.central hx) ⟨y,hy⟩)

#print axioms Peak.central
#print axioms class_two
end SparseAction
end
