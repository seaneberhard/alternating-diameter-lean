import Maximal.Intersection
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Point stabilizers and the cost of recording letters
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

def pin (H : Subgroup G) (x : Ω) := H ⊓ stabilizer G x

theorem mem_pin {g : G} : g ∈ pin H x ↔ g ∈ H ∧ g • x = x := Iff.rfl

theorem pin_le (H : Subgroup G) (x : Ω) : pin H x ≤ H := inf_le_left

theorem orbital (H : Subgroup G) (x : Ω) :
    (pin H x).relIndex H = Nat.card (orbit H x) := by
  rw [pin,inf_relIndex_left,relIndex,stabilizer_subgroupOf]
  exact (Nat.card_congr (orbitEquivQuotientStabilizer H x)).symm

theorem record (H : Subgroup G) (x : Ω) :
    Nat.card (orbit H x) * Nat.card (pin H x) = Nat.card H := by
  rw [←orbital,rel_card (pin_le H x)]

variable [Fintype Ω]

theorem record_le (H : Subgroup G) (x : Ω) :
    Nat.card H ≤ Fintype.card Ω * Nat.card (pin H x) := by
  refine (record H x).symm.le.trans (Nat.mul_le_mul_right _ ?_)
  exact (Nat.card_le_card_of_injective (Subtype.val : orbit H x → Ω)
    Subtype.val_injective).trans_eq Nat.card_eq_fintype_card

theorem collision (H : Subgroup G) (many : Fintype.card Ω < Nat.card H) (x : Ω) :
    ∃ g ∈ H, g ≠ 1 ∧ g • x = x := by
  by_contra! no
  have eq : pin H x = ⊥ := by
    apply (eq_bot_iff_forall _).mpr
    intro g hg
    exact Classical.byContradiction (fun ne => no _ hg.1 ne hg.2)
  have c := record_le H x
  rw [eq,card_bot,mul_one] at c
  exact many.not_ge c

def fixed (Ω : Type*) [Fintype Ω] [MulAction G Ω] (g : G) :=
  univ.filter fun x : Ω => g • x = x

theorem mem_fixed {g : G} : x ∈ fixed Ω g ↔ g • x = x := by simp [fixed]

def Sparse (G Ω : Type*) [Group G] [Fintype Ω] [MulAction G Ω] (F : ℕ) :=
  ∀ g : G, g ≠ 1 → (fixed Ω g).card ≤ F

theorem small_orbit (s : Sparse G Ω F) (many : Fintype.card Ω < Nat.card S)
    (comm : ⁅R,S⁆ = ⊥) (x : Ω) : Nat.card (orbit R x) ≤ F := by
  obtain ⟨g,hg,ne,p⟩ := collision S many x
  have sub : orbit R x ⊆ (fixed Ω g:Set Ω) := by
    rintro _ ⟨a,rfl⟩
    have e := mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp comm a.property) g hg
    apply mem_fixed.mpr
    change g • (a.val • x) = a.val • x
    rw [←mul_smul,e,mul_smul,p]
  have m := Nat.card_le_card_of_injective _ (Set.inclusion_injective sub)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using (m.trans
    (by simpa [Nat.card_eq_fintype_card] using s g ne :
      Nat.card (fixed Ω g : Set Ω) ≤ F))

#print axioms record
#print axioms small_orbit
end SparseAction
end
