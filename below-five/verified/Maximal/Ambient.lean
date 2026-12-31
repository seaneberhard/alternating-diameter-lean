import Maximal.Count

/-!
# Bounding all abelian sections under a fixed point hypothesis

The argument uses the true fixity of the whole finite action.
The conclusion need not apply to a ball in which all the elements
have few fixed points.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

variable [Fintype Ω] [Finite G]

theorem abelian (s : Sparse G Ω F) (room : F*(F+1) < Fintype.card Ω)
    (h : ⁅H,H⁆ = ⊥) : Nat.card H ≤ Fintype.card Ω :=
  le_of_not_gt (fun big => clash s room big big h)

theorem nil_bound (s : Sparse G Ω F) (room : F*(F+1) < Fintype.card Ω)
    (h : ⁅H,H⁆ ≤ centralizer (H:Set G)) : Nat.card H ≤ Fintype.card Ω ^ 3 := by
  let D : Subgroup G := ⁅H,H⁆
  have sub : D ≤ H := commutator_le_self H
  have a : ⁅D,H⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr h
  have b : ⁅D,D⁆ = ⊥ := eq_bot_iff.mpr ((commutator_mono le_rfl sub).trans_eq a)
  obtain ⟨x,y,eq⟩ := two_letters s room (abelian s room b)
  let T := pin (pin H x) y
  have t : T ≤ H := (pin_le _ _).trans (pin_le _ _)
  have comm : ⁅T,T⁆ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [←eq]
    intro g hg
    have i : g ∈ D := commutator_mono t t hg
    have j : g ∈ T := commutator_le_self T hg
    exact ⟨⟨i,j.1.2⟩,j.2⟩
  calc
    _ ≤ Fintype.card Ω * Nat.card (pin H x) := record_le H x
    _ ≤ Fintype.card Ω * (Fintype.card Ω * Nat.card T) :=
      Nat.mul_le_mul_left _ (record_le _ y)
    _ ≤ Fintype.card Ω * (Fintype.card Ω * Fintype.card Ω) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (abelian s room comm))
    _ = _ := by ring

theorem ambient (s : Sparse G Ω F) (room : F*(F+1) < Fintype.card Ω) :
    Bounds G (Fintype.card Ω ^ 3) := by
  have pos : 0 < Fintype.card Ω := (Nat.zero_le _).trans_lt room
  have c : Fintype.card Ω ≤ Fintype.card Ω ^ 3 := by
    simpa using Nat.pow_le_pow_right pos (show 1 ≤ 3 by decide)
  refine ⟨pos.trans_le c,fun _ _ r t => clash s room (c.trans_lt r) (c.trans_lt t),?_⟩
  intro H
  obtain ⟨K,low,z⟩ := class_two H
  exact low.trans (nil_bound s room z)

#print axioms ambient
end SparseAction
end
