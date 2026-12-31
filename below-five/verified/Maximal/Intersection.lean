import Maximal.Commute

/-!
# Large normal subgroups have large intersection

The order bound required on H only involves b and the number of
generators of a group of order at most b squared. We work throughout
in the original ambient group.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace SparseAction
universe u
variable {G : Type u} [Group G] [Finite G]

variable {J H N R S P : Subgroup G} {b k : ℕ}

omit [Finite G] in
theorem central_comm (norm : R ≤ normalizer (P:Set G))
    (central : J ≤ centralizer (P:Set G)) : ⁅J,R⁆ ≤ centralizer (P:Set G) := by
  have a : ⁅P,J⁆ = ⊥ := (commutator_comm P J).trans
    (commutator_eq_bot_iff_le_centralizer.mpr central)
  have i : ⁅R,P⁆ ≤ P := le_normalizer_iff_commutator_le_right.mp norm
  exact commutator_eq_bot_iff_le_centralizer.mp
    (commutator_commutator_eq_bot_of_rotate
      (eq_bot_iff.mpr ((commutator_mono i le_rfl).trans_eq a)) (by rw [a,commutator_bot_left]))

theorem Bounds.intersection (u : Bounds G b)
    (room : b*b < 2^(k+1)) (large : threshold b k < Nat.card H)
    (subR : R ≤ H) (subS : S ≤ H)
    (normR : H ≤ normalizer (R:Set G)) (normS : H ≤ normalizer (S:Set G))
    (r : b < Nat.card R) (s : b < Nat.card S) :
    b < Nat.card (R ⊓ S : Subgroup G) := by
  by_contra! no
  let P := R ⊓ S
  let J := H ⊓ centralizer (P:Set G)
  have nP : H ≤ normalizer (P:Set G) :=
    (le_inf normR normS).trans inf_normalizer_le_normalizer_inf
  have bound : Nat.card P ≤ b*b := no.trans (Nat.le_mul_of_pos_left b u.pos)
  have j : limit b k < Nat.card J := central_big nP bound room large
  have high := u.many room j r
  have other := u.many room j s
  have first : ⁅J,R⁆ ≤ R :=
    le_normalizer_iff_commutator_le_right.mp (inf_le_left.trans normR)
  have next : ⁅J,S⁆ ≤ S :=
    le_normalizer_iff_commutator_le_right.mp (inf_le_left.trans normS)
  have comm : ⁅R,S⁆ ≤ P :=
    le_inf (le_normalizer_iff_commutator_le_left.mp (subS.trans normR))
      (le_normalizer_iff_commutator_le_right.mp (subR.trans normS))
  have c : ⁅J,R⁆ ≤ centralizer (P:Set G) := central_comm (subR.trans nP) inf_le_right
  exact u.clash _ _ (u.weak _ high) ((Nat.le_mul_of_pos_left b u.pos).trans_lt other)
    (derived_central ((commutator_mono first next).trans comm) c)

#print axioms Bounds.intersection
end SparseAction
end
