import CoprimeOrbit.Limit
import Mathlib.GroupTheory.Sylow

/-!
# Elementary abelian sections of the automorphism image

Apply the abelianization estimate inside a Sylow subgroup. We need
no bound for a Sylow subgroup whose prime divides the order of B.
-/
open Subgroup Finset MulAction SparseAction
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}
variable {m : ℕ} {ι : Type*} {X : Fin n → Subgroup B}


def Sections (G : Type*) [Group G] (q b : ℕ) :=
  ∀ H J : Subgroup G, H ≤ J → ⁅J,J⁆ ≤ H → (∀ a ∈ J, a^q ∈ H) → H.relIndex J ≤ b

theorem Profile.below {A : Type*} [Group A] (s : Profile f X m) (u : A →* G) :
    Profile (f.comp u) X m :=
  ⟨s.small,fun a => s.moves (u a),s.few⟩

theorem faithful_comp {A : Type*} [Group A] {u : A →* G} (h : FaithfulOn f ⊤)
    (inj : Function.Injective u) : FaithfulOn (f.comp u) ⊤ := by
  intro g _ t
  apply inj
  rw [map_one]
  exact h (u g) (mem_top _) t

variable [Finite G]

theorem q_index (sub : H ≤ J) (ab : ⁅J,J⁆ ≤ H) (pow : ∀ a ∈ J, a^q ∈ H) :
    ∃ i : ℕ, (H.subgroupOf J).index ∣ q^i := by
  let K := H.subgroupOf J
  have normal : J ≤ normalizer (H:Set G) :=
    le_normalizer_iff_commutator_le_right.mpr ((commutator_mono le_rfl sub).trans ab)
  let : K.Normal := normal_subgroupOf_of_le_normalizer normal
  have claim : IsPGroup q (J ⧸ K) := by
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective K x
    refine ⟨1,?_⟩
    rw [pow_one,←map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (show g^q ∈ K from pow g.val g.property)
  rw [index_eq_card]
  exact isPGroup_iff_card_dvd_pow.mp claim

theorem sylow_index (prime : q.Prime)
    (sub : H ≤ J) (ab : ⁅J,J⁆ ≤ H) (pow : ∀ a ∈ J, a^q ∈ H) (S : Sylow q J) :
    H.relIndex J ≤ mass (S : Subgroup J) := by
  have : Fact q.Prime := ⟨prime⟩
  let K := H.subgroupOf J
  let P := (S : Subgroup J)
  obtain ⟨i,dv⟩ := q_index sub ab pow
  have cop : Nat.Coprime P.index K.index :=
    Nat.Coprime.of_dvd_right dv (Nat.Prime.coprime_pow_of_not_dvd prime S.not_dvd_index)
  have u : K.index ∣ K.relIndex P * P.index := by
    rw [←inf_relIndex_left,relIndex_mul_index (show P ⊓ K ≤ P from inf_le_left)]
    exact index_dvd_of_le inf_le_right
  have sep : K.index ∣ K.relIndex P := cop.symm.dvd_of_dvd_mul_right u
  have low : ⁅P,P⁆ ≤ K := by
    apply commutator_le.mpr
    intro a _ b _
    exact ab (commutator_mem_commutator a.property b.property)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero rel_ne) sep).trans (relIndex_le_of_le_left low rel_ne)

theorem Profile.sections [Finite B] (s : Profile f X m)
    (h : FaithfulOn f ⊤) (room : Avoid n k m) (hk : 0 < k)
    (small : Nat.card B ≤ 2^(n^2)) (prime : q.Prime) (cp : Nat.Coprime q (Nat.card B)) :
    Sections G q (n^(6*k)) := by
  intro H J sub ab power
  let : Fact q.Prime := ⟨prime⟩
  let S : Sylow q J := Sylow.nonempty.some
  let P := (S : Subgroup J)
  let u := J.subtype.comp P.subtype
  have inj : Function.Injective u := J.subtype_injective.comp P.subtype_injective
  have act := s.below u
  have faithful := faithful_comp h inj
  obtain ⟨i,dv⟩ := isPGroup_iff_card_dvd_pow.mp S.isPGroup
  have ok : Nat.Coprime (Nat.card P) (Nat.card B) :=
    Nat.Coprime.of_dvd_left dv (cp.pow_left i)
  obtain ⟨C,large,z⟩ := class_two (⊤ : Subgroup P)
  rw [mass_top,←mass_eq P] at large
  exact (sylow_index prime sub ab power S).trans (large.trans
    (act.limit room hk small (faithful.sub le_top)
      (Nat.Coprime.of_dvd_left (card_subgroup_dvd_card C) ok) z))

#print axioms sylow_index
#print axioms Profile.sections
end CoprimeOrbit
end
