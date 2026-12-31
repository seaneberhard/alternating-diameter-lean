import Maximal.Generators

/-!
# Two consequences of the bound on commuting subgroups

If N is larger than b and J is very large, the commutator subgroup
[J,N] is larger than b squared. Otherwise its centralizer in J is
large enough that its derived subgroup contradicts the hypothesis
on commuting subgroups.
-/
open Subgroup
open scoped Classical
noncomputable section
namespace SparseAction
universe u
variable {G : Type u} [Group G] [Finite G]

variable {J H N R S P : Subgroup G} {b k : ℕ}

structure Bounds (G : Type*) [Group G] (b : ℕ) : Prop where
  pos : 1 ≤ b
  clash : ∀ R S : Subgroup G, b < Nat.card R → b < Nat.card S → ⁅R,S⁆ = ⊥ → False
  ab : ∀ H : Subgroup G, mass H ≤ b

def limit (b k : ℕ) := (b*b)^k*(b*b)
def threshold (b k : ℕ) := (b*b)^k*limit b k

theorem central_big (norm : J ≤ normalizer (P : Set G)) (size : Nat.card P ≤ b*b)
    (room : b*b < 2^(k+1)) {m : ℕ} (big : (b*b)^k*m < Nat.card J) :
    m < Nat.card (J ⊓ centralizer (P:Set G) : Subgroup G) := by
  have a := centralizer_count P size room
  have c := (relIndex_le_of_le_right norm rel_ne).trans a
  by_contra! e
  rw [inf_comm J] at e
  exact big.not_ge ((relIndex_mul_card (centralizer (P:Set G)) J).symm.le.trans (Nat.mul_le_mul c e))

omit [Finite G] in
theorem derived_central (i : ⁅H,N⁆ ≤ P) (j : H ≤ centralizer (P:Set G)) :
    ⁅⁅H,H⁆,N⁆ = ⊥ := by
  have a : ⁅P,H⁆ = ⊥ := (commutator_comm P H).trans
    (commutator_eq_bot_iff_le_centralizer.mpr j)
  have l : ⁅⁅H,N⁆,H⁆ = ⊥ :=
    eq_bot_iff.mpr ((commutator_mono i le_rfl).trans_eq a)
  exact commutator_commutator_eq_bot_of_rotate l (by rw [commutator_comm N H]; exact l)

namespace Bounds
variable (u : Bounds G b)
include u

omit [Finite G] in
theorem weak (R : Subgroup G) (large : b*b < Nat.card R) : b < Nat.card (⁅R,R⁆ : Subgroup G) := by
  by_contra! no
  exact large.not_ge ((mass_card R).symm.le.trans (Nat.mul_le_mul (u.ab R) no))

theorem many (room : b*b < 2^(k+1)) (large : limit b k < Nat.card J)
    (size : b < Nat.card N) : b*b < Nat.card (⁅J,N⁆ : Subgroup G) := by
  by_contra! no
  have c := central_big (normalizer_commutator_ge_left J N) no room large
  exact u.clash _ N (u.weak _ c) size
    (derived_central (commutator_mono inf_le_left le_rfl) inf_le_right)

end Bounds
#print axioms Bounds.many
end SparseAction
end
