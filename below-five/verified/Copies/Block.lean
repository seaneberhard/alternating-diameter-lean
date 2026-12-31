import Copies.Table

/-!
# Keeping one in every m copies

Within a joint orbit having l copies of an H-action, select
floor(l/m) whole copies. This removes the need to choose one
dyadic interval for the multiplicity.
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}

structure Packed (H K : Subgroup (A n)) (m : ℕ) (Y X : Finset (Fin n)) : Prop where
  sub : X ⊆ Y
  stable : Respect H X
  big : Y.card ≤ 2*m*X.card
  test : ∀ T : Finset (Fin n), Respect K T → m*(X ∩ T).card ≤ (Y ∩ T).card

theorem rounding (hm : 0 < m) (large : m ≤ k) :
    m*(k/m) ≤ k ∧ k ≤ 2*m*(k/m) := by
  have a := Nat.mod_add_div k m
  have b := Nat.mod_lt k hm
  have c : m ≤ m*(k/m) := Nat.le_mul_of_pos_right _ (Nat.div_pos large hm)
  rw [mul_assoc]
  omega

theorem Across.block (h : Across H K) (hm : 0 < m)
    (many : m*(orbit H x).card ≤ (orbit (H ⊔ K) x).card) :
    ∃ X, Packed H K m (orbit (H ⊔ K) x) X := by
  have stays := (Respect.whole (H ⊔ K) x).sub (show H ≤ H ⊔ K from le_sup_left)
  obtain ⟨I,p,s,e⟩ := split stays
  have total := h.total p s
  rw [e] at total
  have low : m ≤ I.card := le_of_mul_le_mul_right (many.trans_eq total) (ShortNormal.orbits_ne H x)
  have b := rounding hm low
  obtain ⟨J,sub,card⟩ := exists_subset_card_eq (Nat.div_le_self I.card m)
  have sep : (J:Set (Fin n)).PairwiseDisjoint (orbit H) :=
    fun _ u _ v ne => s (sub u) (sub v) ne
  have t := h.total (sub.trans p) sep
  refine ⟨J.biUnion (orbit H),biUnion_subset.mpr (fun _ hj => stays.inside (p (sub hj))),
    Respect.many (fun i _ => Respect.whole H i),?_,?_⟩
  · rw [total,t,card,←mul_assoc]
    exact Nat.mul_le_mul_right _ b.2
  intro T a
  have u := h.table p s a
  rw [e] at u
  rw [u,h.table (sub.trans p) sep a,card,←mul_assoc]
  exact Nat.mul_le_mul_right _ b.1

#print axioms Across.block
end Copies
end
