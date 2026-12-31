import Actions.Zones
import OrderJoin.Large

/-!
# Restriction to the union of all blocks

The setwise stabilizer acts on P. We count its distinct short records
and lift the large-order element through this action.
-/
open Finset Equiv Real Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] (f : G →* Perm Ω) (d : Gauge G) (P : Finset Ω)

def stabilizer : Subgroup G where
  carrier := {x | Keeps f x P}
  mul_mem' a b := Keeps.mul a b
  one_mem' := Keeps.id _ _
  inv_mem' a := Keeps.inv a

def restrictedAction : stabilizer f P →* Perm P where
  toFun x :=
    let keep : Keeps f x.val P := x.property
    { toFun := fun a => ⟨f x.val a,(keep _).mpr a.property⟩
      invFun := fun a => ⟨f x.val⁻¹ a,(keep.inv _).mpr a.property⟩
      left_inv := by
        intro a
        apply Subtype.ext
        change f x.val⁻¹ (f x.val a) = a
        rw [map_inv]
        exact (f x.val).symm_apply_apply _
      right_inv := by
        intro a
        apply Subtype.ext
        change f x.val (f x.val⁻¹ a) = a
        rw [map_inv]
        exact (f x.val).apply_symm_apply _ }
  map_one' := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    change f 1 a = a
    rw [map_one]
    rfl
  map_mul' x y := by
    apply Equiv.ext
    intro a
    apply Subtype.ext
    change f (x.val*y.val) a = f x.val (f y.val a)
    rw [map_mul,Perm.mul_apply]

def restrictedGauge : Gauge (stabilizer f P) where
  dist x := d.dist x.val
  unit := d.unit
  rev x := d.rev x.val
  triangle x y := d.triangle x.val y.val

variable [Fintype Ω]
open Record

theorem realise (R : ℝ) :
    ∃ X : Finset (Perm P), X.card = count f (J f d R P ∅) P ∧
      ∀ x ∈ X, ∃ u : stabilizer f P, restrictedAction f P u=x ∧
        (restrictedGauge f d P).dist u ≤ R := by
  let D := Record f (J f d R P ∅) P
  let s : D → stabilizer f P := fun t => ⟨rep t,(belongs t).2.1⟩
  let F : D → Perm P := fun t => restrictedAction f P (s t)
  have injective : Function.Injective F := by
    intro t u h
    apply unique
    intro a ha
    exact congrArg Subtype.val (congrArg (fun g : Perm P => g ⟨a,ha⟩) h)
  refine ⟨univ.image F,?_,?_⟩
  · rw [card_image_of_injective _ injective,card_univ]
    exact card_count _ _ _
  · intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact ⟨s t,rfl,(belongs t).1⟩

theorem from_count [Finite G] {R : ℝ} {t : ℕ} (hr : 0 ≤ R)
    (size : TwoReadings.Size t P.card)
    (big : P.card^(9*P.card) ≤ (count f (J f d R P ∅) P)^10) :
    ∃ x, d.dist x ≤ (TwoReadings.budget t P.card:ℝ)*R ∧ 2^t ≤ orderOf x := by
  obtain ⟨X,card,cheap⟩ := realise f d P R
  rw [← card,← Fintype.card_coe] at big
  rw [← Fintype.card_coe] at size
  obtain ⟨u,c,h⟩ := TwoReadings.lift_order (restrictedGauge f d P)
    (restrictedAction f P) size big hr cheap
  rw [Fintype.card_coe] at c
  exact ⟨u.val,c,h.trans_eq (orderOf_injective (stabilizer f P).subtype Subtype.coe_injective u).symm⟩

#print axioms from_count
end JoinActions
end
