import SmallAction.Station

/-!
# The quotient order divided by the square of the orbit size doubles

The proof uses only natural number arithmetic. The orbit shrinks or
the quotient grows, before paying for the choice of child orbit.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {X Y W : Set Ω} {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

variable {V U : Subgroup G}

theorem gain {X Y Z q t r : ℕ} (a : Y ≤ X) (z : Z ≤ X)
    (h : 2*q ≤ t ∨ (q ≤ t ∧ 2*Y ≤ X)) (g : t*Y ≤ r*Z) :
    2*q*Y^2 ≤ r*X^2 := by
  have b : 2*q*Y ≤ t*X := by
    rcases h with m|⟨m,e⟩
    · exact Nat.mul_le_mul m a
    rw [mul_comm 2 q,mul_assoc]
    exact Nat.mul_le_mul m e
  calc
    _ = 2*q*Y*Y := by ring
    _ ≤ t*X*Y := Nat.mul_le_mul_right _ b
    _ = t*Y*X := by ring
    _ ≤ r*X*X := Nat.mul_le_mul_right _ (g.trans (Nat.mul_le_mul_left _ z))
    _ = _ := by ring

variable [Finite G] [Fintype Ω]

theorem advance (u : Bounds G b) (room : b*b < 2^(k+1))
    (a : Station b H J x) (move : Step H J x V U) (big : threshold b k < Nat.card V) :
    ∃ (J' : Subgroup G) (y : Ω), Station b V J' y ∧
      2*H.relIndex J*Nat.card (orbit V y)^2 ≤ V.relIndex J'*Nat.card (orbit H x)^2 := by
  have low := (card_le_of_le (kernel_sub move.below (orbit H x))).trans a.small
  obtain ⟨y,mem,p⟩ := choose_orbit u room big low
  let J' := keep U (orbit V y)
  have sub : V ≤ J' := (orbital_stable V y).into move.sub
  have inside : J' ≤ U := keep_le _ _
  have e : ⁅J',J'⁆ ≤ V := (commutator_mono inside inside).trans move.ab
  have l : orbit U y ⊆ orbit H x := (a.invariant.sub move.inside).orbit_sub mem
  have m : orbit V y ⊆ orbit H x := ((orbital_stable H x).sub move.below).orbit_sub mem
  refine ⟨J',y,⟨sub,e,keep_stable _ _,p⟩,?_⟩
  exact gain (Set.ncard_le_ncard m) (Set.ncard_le_ncard l)
    (move.gain.imp_right (fun h => ⟨h.1,h.2 y mem⟩)) (restrict_score move.sub move.ab y)

#print axioms advance
end SparseAction
end
