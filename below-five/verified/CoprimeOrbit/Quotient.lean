import CoprimeOrbit.Observe
import CoprimeOrbit.Size

/-!
# Action of the stabilizer on the small quotient
-/
open Subgroup Finset MulAction SparseAction
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}
variable {m : ℕ} {ι : Type*} {X : Fin n → Subgroup B}


def restrict (f : G →* MulAut B) (T : Subgroup B)
    (P : Subgroup G) (stable : ∀ a ∈ P, T.map (f a).toMonoidHom = T) :
    P →* MulAut (B ⧸ T) where
  toFun a := QuotientGroup.congr T T (f a.val) (stable a.val a.property)
  map_one' := by
    apply MulEquiv.ext
    intro y
    refine QuotientGroup.induction_on y ?_
    intro b
    change (↑(f 1 b) : B ⧸ T) = ↑b
    rw [map_one,MulAut.one_apply]
  map_mul' a b := by
    apply MulEquiv.ext
    intro y
    refine QuotientGroup.induction_on y ?_
    intro z
    change (↑(f (a.val*b.val) z) : B ⧸ T) = ↑(f a.val (f b.val z))
    rw [map_mul,MulAut.mul_apply]

theorem faithful {P : Subgroup G} (sub : P ≤ U)
    (stable : ∀ a ∈ P, T.map (f a).toMonoidHom = T) (see : blind f U T = ⊥) :
    FaithfulOn (restrict f T P stable) ⊤ := by
  intro a _ fixed
  apply Subtype.ext
  change a.val = 1
  apply mem_bot.mp
  rw [← see]
  refine mem_blind.mpr ⟨sub a.property,fun x => ?_⟩
  exact QuotientGroup.eq_iff_div_mem.mp (show (↑(f a.val x) : B ⧸ T) = ↑x from fixed ↑x)

theorem lift_class {P : Subgroup G} (sub : P ≤ U) (z : ⁅U,U⁆ ≤ centralizer (U:Set G)) :
    ⁅(⊤ : Subgroup P),⊤⁆ ≤ centralizer ((⊤ : Subgroup P):Set P) := by
  intro a ha
  have h : a.val ∈ ⁅P,P⁆ := by
    rw [←map_subtype_commutator]
    exact ⟨a,ha,rfl⟩
  apply mem_centralizer_iff.mpr
  intro b _
  exact Subtype.ext (mem_centralizer_iff.mp (z (commutator_mono sub sub h)) _
    (sub b.property))

theorem bound_pin [Finite B] (U : Subgroup G) (T : Subgroup B)
    (cp : Nat.Coprime (Nat.card U) (Nat.card B)) (z : ⁅U,U⁆ ≤ centralizer (U:Set G))
    (see : blind f U T = ⊥) :
    let _ := onSubgroups f
    Nat.card (pin U T) ≤ Nat.card (B ⧸ T)^2 := by
  let _ := onSubgroups f
  have sub := pin_le U T
  have stable : ∀ a ∈ pin U T, T.map (f a).toMonoidHom = T :=
    fun _ h => (mem_pin.mp h).2
  have h := faithful sub stable see
  have q := Nat.Coprime.of_dvd_right (card_quotient_dvd_card T)
    (Nat.Coprime.of_dvd_left (card_dvd_of_le sub) cp)
  have up := class_bound h (by rw [card_top]; exact q) (lift_class sub z)
  rwa [card_top] at up

#print axioms bound_pin
end CoprimeOrbit
end
