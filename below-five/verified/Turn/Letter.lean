import Turn.Orbit

/-!
# Letter stabilizers of a normalized subgroup

Work with the actual image of the normalizer in the automorphism
group. The kernel of that action need not satisfy any size bound.
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
variable {G : Type*} [Group G] {n k d m q : ℕ} [MulAction G (Fin n)]
    {J V W : Subgroup G} {a : G}


def letter (V : Subgroup G) (i : Fin n) := stabilizer V i

abbrev acting (V : Subgroup G) := V.normalizerMonoidHom.range
abbrev evaluation (V : Subgroup G) := (acting V).subtype

def fixedLetters (a : G) (n : ℕ) [MulAction G (Fin n)] :=
  univ.filter (fun i : Fin n => a • i = i)

def Few (V : Subgroup G) (n : ℕ) [MulAction G (Fin n)] (m : ℕ) :=
  ∀ a ∈ V, a ≠ 1 → (fixedLetters a n).card ≤ m

local instance comm (V : Subgroup G) [h : IsMulCommutative V] : CommGroup V :=
  Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr h)

theorem faithful (V : Subgroup G) [IsMulCommutative V] : FaithfulOn (B:=↥V) (evaluation V) ⊤ := by
  intro a _ h
  exact Subtype.ext (MulEquiv.ext h)

theorem translates (V : Subgroup G) (g : acting V) (i : Fin n) :
    ∃ j : Fin n, (letter V i).map (evaluation V g).toMonoidHom = letter V j := by
  obtain ⟨w,hw⟩ := MonoidHom.mem_range.mp g.property
  refine ⟨w.val • i,?_⟩
  have test (a : V) : evaluation V g a ∈ letter V (w.val • i) ↔ a ∈ letter V i := by
    change (g.val a).val • (w.val • i) = w.val • i ↔ a.val • i = i
    rw [←hw]
    change (w.val*a.val*w.val⁻¹) • (w.val • i) = w.val • i ↔ _
    rw [mul_smul,inv_smul_smul,mul_smul]
    exact (MulAction.injective w.val).eq_iff
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (test a).mpr ha
  intro h
  obtain ⟨a,rfl⟩ := g.val.surjective x
  exact ⟨a,(test a).mp h,rfl⟩

theorem letter_profile [IsMulCommutative V] (few : Few V n m) :
    Profile (B:=↥V) (evaluation V) (letter V (n:=n)) m := by
  refine ⟨?_,translates V,?_⟩
  · intro i
    have bd := Nat.card_le_card_of_injective
      (Subtype.val : orbit V i → Fin n) Subtype.val_injective
    rw [Nat.card_congr (orbitEquivQuotientStabilizer V i),Nat.card_fin] at bd
    exact bd
  intro a ha
  have e : marks (letter (n:=n) V) a = fixedLetters a.val n := by
    ext i
    simp only [marks,fixedLetters,mem_filter]
    rfl
  rw [e]
  exact few a.val a.property (fun e => ha (Subtype.ext e))

#print axioms translates
#print axioms letter_profile
end Turn
end
