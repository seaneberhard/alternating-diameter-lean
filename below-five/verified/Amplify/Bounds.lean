import Amplify.Three

/-!
# Class-two subgroups and abelian sections
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}
variable [Fintype Ω] [Finite G]

theorem class_bound (s : Sparse G Ω F) (room : Room (Fintype.card Ω) F)
    (cross : CrossBound G (Fintype.card Ω))
    (h : ⁅H,H⁆ ≤ centralizer (H:Set G)) : Nat.card H ≤ Fintype.card Ω ^ 4 := by
  let D : Subgroup G := ⁅H,H⁆
  have sub : D ≤ H := commutator_le_self H
  have a : ⁅D,H⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr h
  have b : ⁅D,D⁆ = ⊥ := eq_bot_iff.mpr ((commutator_mono le_rfl sub).trans_eq a)
  obtain ⟨x,y,z,eq⟩ := three_letters s room (cross.ab b)
  let T := pin (pin (pin H x) y) z
  have t : T ≤ H := (pin_le _ _).trans ((pin_le _ _).trans (pin_le _ _))
  have comm : ⁅T,T⁆ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [←eq]
    intro g hg
    have i : g ∈ D := commutator_mono t t hg
    have j : g ∈ T := commutator_le_self T hg
    exact ⟨⟨⟨i,j.1.1.2⟩,j.1.2⟩,j.2⟩
  calc
    _ ≤ Fintype.card Ω * Nat.card (pin H x) := record_le H x
    _ ≤ Fintype.card Ω * (Fintype.card Ω * Nat.card (pin (pin H x) y)) :=
      Nat.mul_le_mul_left _ (record_le _ y)
    _ ≤ Fintype.card Ω * (Fintype.card Ω * (Fintype.card Ω * Nat.card T)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (record_le _ z))
    _ ≤ Fintype.card Ω * (Fintype.card Ω * (Fintype.card Ω * Fintype.card Ω)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cross.ab comm)))
    _ = _ := by ring

theorem with_cross (s : Sparse G Ω F) (room : Room (Fintype.card Ω) F)
    (cross : CrossBound G (Fintype.card Ω)) :
    Bounds G (Fintype.card Ω ^ 4) := by
  have pos : 0 < Fintype.card Ω := (Nat.zero_le _).trans_lt room.positive
  have c : Fintype.card Ω ≤ Fintype.card Ω ^ 4 := by
    simpa using Nat.pow_le_pow_right pos (show 1 ≤ 4 by decide)
  refine ⟨pos.trans_le c,fun R S r t => cross R S (c.trans_lt r) (c.trans_lt t),?_⟩
  intro H
  obtain ⟨K,low,z⟩ := class_two H
  exact low.trans (class_bound s room cross z)


#print axioms with_cross
end SparseAction
end
