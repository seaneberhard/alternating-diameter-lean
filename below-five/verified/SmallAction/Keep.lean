import SmallAction.Pieces

/-!
# Restricting to the stabilizer of a child orbit

For H ≤ J with abelian quotient we use its order as a score. If J is
restricted to keep the orbit of x under H, the score falls by a factor
at most the ratio of the two orbit sizes at x.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {X Y W : Set Ω} {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

def keep (J : Subgroup G) (Y : Set Ω) : Subgroup G where
  carrier := {g | g ∈ J ∧ ∀ z, g • z ∈ Y ↔ z ∈ Y}
  one_mem' := ⟨J.one_mem,fun _ => by rw [one_smul]⟩
  mul_mem' := by
    rintro g h ⟨a,s⟩ ⟨b,t⟩
    exact ⟨J.mul_mem a b,fun z => by rw [mul_smul,s,t]⟩
  inv_mem' := by
    rintro g ⟨a,s⟩
    refine ⟨J.inv_mem a,fun z => ?_⟩
    exact (s (g⁻¹ • z)).symm.trans (by rw [smul_inv_smul])

theorem keep_le (J : Subgroup G) (Y : Set Ω) : keep J Y ≤ J := fun _ h => h.1

theorem stable.into (h : stable H Y) (sub : H ≤ J) : H ≤ keep J Y := by
  intro g hg
  refine ⟨sub hg,fun z => ⟨fun t => ?_,h _ hg _⟩⟩
  simpa using h _ (H.inv_mem hg) _ t

theorem keep_stable (J : Subgroup G) (Y : Set Ω) : stable (keep J Y) Y :=
  fun _ h _ => (h.2 _).mpr

theorem normal_in (sub : H ≤ J) (ab : ⁅J,J⁆ ≤ H) : J ≤ normalizer (H:Set G) :=
  le_normalizer_iff_commutator_le_right.mpr ((commutator_mono le_rfl sub).trans ab)

theorem pin_sub (sub : H ≤ J) (x : Ω) : pin H x ≤ pin J x := inf_le_inf sub le_rfl

theorem pin_ab (ab : ⁅J,J⁆ ≤ H) (x : Ω) : ⁅pin J x,pin J x⁆ ≤ pin H x :=
  le_inf ((commutator_mono (pin_le J x) (pin_le J x)).trans ab)
    ((commutator_le_self (pin J x)).trans inf_le_right)

theorem orbit_normal (normal : J ≤ normalizer (H:Set G)) {g : G} (mem : g ∈ J) :
    ∀ z ∈ orbit H x, g • z ∈ orbit H (g • x) := by
  rintro _ ⟨v,rfl⟩
  have m := le_normalizer_iff.mp normal g mem v.val v.property
  refine ⟨⟨_,m⟩,?_⟩
  change (g*v.val*g⁻¹) • (g • x) = g • (v.val • x)
  rw [mul_smul,inv_smul_smul,mul_smul]

theorem pin_keep (sub : H ≤ J) (ab : ⁅J,J⁆ ≤ H) (x : Ω) :
    pin J x ≤ keep J (orbit H x) := by
  apply stable.into _ (pin_le J x)
  intro g h z hz
  have a := orbit_normal (normal_in sub ab) h.1 z hz
  rw [show g • x=x from h.2] at a
  exact a

variable [Finite G] [Finite Ω]

omit [Finite G] [Finite Ω] in
theorem pin_score (sub : H ≤ J) (x : Ω) :
    (pin H x).relIndex (pin J x) * Nat.card (orbit J x) =
      H.relIndex J * Nat.card (orbit H x) := by
  rw [←orbital,←orbital,relIndex_mul_relIndex _ _ _ (pin_sub sub x) (pin_le J x),
    mul_comm,relIndex_mul_relIndex _ _ _ (pin_le H x) sub]

omit [Finite Ω] in
theorem restrict_score (sub : H ≤ J) (ab : ⁅J,J⁆ ≤ H) (x : Ω) :
    H.relIndex J * Nat.card (orbit H x) ≤
      H.relIndex (keep J (orbit H x)) * Nat.card (orbit J x) := by
  rw [←pin_score sub]
  apply Nat.mul_le_mul_right
  have c := relIndex_le_of_le_right (H:=H) (pin_keep sub ab x) rel_ne
  rw [←inf_relIndex_right,show H ⊓ pin J x = pin H x by
    rw [pin,pin,←inf_assoc,inf_of_le_left sub]] at c
  exact c

#print axioms restrict_score
end SparseAction
end
