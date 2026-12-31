import CoprimeOrbit.Regular

/-!
# Two vectors suffice for class two groups of coprime order
-/
open Subgroup
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}

def stabilizes (f : G →* MulAut B) (U : Subgroup G) (x : B) : Subgroup G where
  carrier := {g | g ∈ U ∧ f g x = x}
  one_mem' := ⟨U.one_mem,by simp⟩
  mul_mem' := by
    rintro a b ⟨ha,e⟩ ⟨hb,t⟩
    exact ⟨U.mul_mem ha hb,by rw [map_mul,MulAut.mul_apply,t,e]⟩
  inv_mem' := by
    rintro a ⟨m,e⟩
    refine ⟨U.inv_mem m,(f a).injective ?_⟩
    rw [←MulAut.mul_apply,←map_mul,mul_inv_cancel,map_one,MulAut.one_apply,e]

def FaithfulOn (f : G →* MulAut B) (U : Subgroup G) :=
  ∀ g ∈ U, (∀ x, f g x = x) → g = 1

theorem FaithfulOn.sub (f₁ : FaithfulOn f U) (s : H ≤ U) : FaithfulOn f H :=
  fun _ m => f₁ _ (s m)

theorem vanish (h : FaithfulOn f U) {P} (c : Certificate f U ⊤ x P)
    (m : a ∈ U) (eq : f a x = x) : a = 1 :=
  h _ m (fun z => c.regular _ m eq z (mem_top _))

theorem difference (e : f a x = f b x) : f (a⁻¹*b) x = x := by
  apply (f a).injective
  rw [←MulAut.mul_apply,←map_mul,mul_inv_cancel_left,e]

theorem class_bound [Finite B] (h : FaithfulOn f U)
    (cp : Nat.Coprime (Nat.card U) (Nat.card B)) (z : ⁅U,U⁆ ≤ centralizer (U:Set G)) :
    Nat.card U ≤ Nat.card B ^ 2 := by
  let D := ⁅U,U⁆
  have s : D ≤ U := commutator_le_self U
  have ab : ⁅D,D⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr (z.trans (centralizer_le s))
  obtain ⟨x,P,e⟩ := certificate (Compatible.of_comm ab f)
    (Nat.Coprime.of_dvd_left (card_dvd_of_le s) cp)
  let L := stabilizes f U x
  have sub : L ≤ U := fun _ m => m.1
  have comm : ⁅L,L⁆ = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    exact mem_bot.mpr (vanish (h.sub s) e (commutator_mono sub sub ha)
      (show a ∈ L from commutator_le_self _ ha).2)
  obtain ⟨y,Q,t⟩ := certificate (Compatible.of_comm comm f)
    (Nat.Coprime.of_dvd_left (card_dvd_of_le sub) cp)
  let read := fun a : U => (f a.val x,f a.val y)
  have inj : Function.Injective read := by
    intro a b r
    have m : a.val⁻¹*b.val ∈ L :=
      ⟨U.mul_mem (U.inv_mem a.property) b.property,difference (congrArg Prod.fst r)⟩
    exact Subtype.ext (inv_mul_eq_one.mp
      (vanish (h.sub sub) t m (difference (congrArg Prod.snd r))))
  have b := Nat.card_le_card_of_injective read inj
  rwa [Nat.card_prod,←pow_two] at b

#print axioms class_bound
end CoprimeOrbit
end
