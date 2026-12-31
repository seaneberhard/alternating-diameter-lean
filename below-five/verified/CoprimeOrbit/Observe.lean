import CoprimeOrbit.Profiles

/-!
# No class two group can be invisible on two suitable samples

For the first sample detect every element of the derived group.
What remains acts abelianly and can be detected by the second.
-/
open Subgroup Finset MulAction SparseAction
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}
variable {m : ℕ} {ι : Type*} {X : Fin n → Subgroup B}

def blind (f : G →* MulAut B) (U : Subgroup G) (T : Subgroup B) : Subgroup G where
  carrier := {a | a ∈ U ∧ ∀ x, f a x / x ∈ T}
  one_mem' := ⟨U.one_mem,by simp⟩
  mul_mem' := by
    rintro a b ⟨ha,e⟩ ⟨hb,t⟩
    refine ⟨U.mul_mem ha hb,fun x => ?_⟩
    rw [map_mul,MulAut.mul_apply]
    simpa only [div_mul_div_cancel] using T.mul_mem (e (f b x)) (t x)
  inv_mem' := by
    rintro a ⟨ha,e⟩
    refine ⟨U.inv_mem ha,fun x => ?_⟩
    have h := T.inv_mem (e (f a⁻¹ x))
    rwa [←MulAut.mul_apply,←map_mul,mul_inv_cancel,map_one,MulAut.one_apply,inv_div] at h

theorem mem_blind :
    a ∈ blind f U T ↔ a ∈ U ∧ ∀ x, f a x / x ∈ T := Iff.rfl

theorem blind_le : blind f U T ≤ U := fun _ h => h.1

variable [Finite B]

theorem Profile.detect (s : Profile f X m) (room : Avoid n k m)
    (small : Nat.card B ≤ 2^(n^2)) (h : FaithfulOn f U)
    (cp : Nat.Coprime (Nat.card U) (Nat.card B))
    (ab : ⁅U,U⁆ = ⊥) :
    ∃ P : Fin k → Fin n, blind f U (packet X P) = ⊥ := by
  obtain ⟨x,Z,c⟩ := certificate (Compatible.of_comm ab f) cp
  have z := c.bound
  rw [card_top] at z
  obtain ⟨P,no⟩ := s.avoid room ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (z.trans small)) c.list
  refine ⟨P,(eq_bot_iff_forall _).mpr ?_⟩
  intro a ha
  obtain ⟨u,b⟩ := mem_blind.mp ha
  apply h a u
  have clean : ∀ z ∈ Z, z ∉ moved ⊤ f a := by
    intro w hw v
    obtain ⟨y,_,rfl⟩ := mem_moved.mp v
    exact no _ hw (b y)
  exact fun y => c.seen _ u clean y (mem_top _)

theorem Profile.observe (s : Profile f X m) (room : Avoid n k m)
    (small : Nat.card B ≤ 2^(n^2)) (h : FaithfulOn f U)
    (cp : Nat.Coprime (Nat.card U) (Nat.card B))
    (z : ⁅U,U⁆ ≤ centralizer (U:Set G)) :
    ∃ P : Fin k ⊕ Fin k → Fin n, blind f U (packet X P) = ⊥ := by
  have d := commutator_le_self U
  have ab := commutator_eq_bot_iff_le_centralizer.mpr (z.trans (centralizer_le d))
  obtain ⟨P,hit⟩ := s.detect room small (h.sub d) (Nat.Coprime.of_dvd_left
    (card_dvd_of_le d) cp) ab
  let H := blind f U (packet X P)
  have low : H ≤ U := blind_le
  have ok : ⁅H,H⁆ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [←hit]
    exact fun _ ha => mem_blind.mpr ⟨commutator_mono low low ha,
      (mem_blind.mp (show _ ∈ H from commutator_le_self H ha)).2⟩
  obtain ⟨Q,e⟩ := s.detect room small (h.sub low) (Nat.Coprime.of_dvd_left
    (card_dvd_of_le low) cp) ok
  refine ⟨Sum.elim P Q,eq_bot_iff.mpr ?_⟩
  rw [←e]
  intro a ha
  obtain ⟨u,b⟩ := mem_blind.mp ha
  exact mem_blind.mpr ⟨mem_blind.mpr ⟨u,fun x => mem_packet.mpr
    (fun i => mem_packet.mp (b x) (.inl i))⟩,fun x => mem_packet.mpr
      (fun i => mem_packet.mp (b x) (.inr i))⟩

#print axioms Profile.detect
#print axioms Profile.observe
end CoprimeOrbit
end
