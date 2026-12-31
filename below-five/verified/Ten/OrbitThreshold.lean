import Ten.DisjointTiles

/-!
# Size thresholds for the relabelling tests

The counting arguments below are finite. We state them with a
general orbit cutoff K and numerical bounds on the exceptional
sets. The application takes K = n^0.493.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

open Ten.Involution

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {P Q : Subgroup G} {K : ℝ} {D : G → Prop} {x : X} {a b : G}

def largeOrbits (P : Subgroup G) (X : Type*) [Fintype X] [MulAction G X] (K : ℝ) :=
  univ.filter fun x : X => K < ((patch P x).card:ℝ)

def Cut (P : Subgroup G) (X : Type*) [Fintype X] [MulAction G X] (K : ℝ) :=
  ((largeOrbits P X K).card:ℝ) ≤ 1e-12*Fintype.card X

theorem Cut.turn (p : Cut P X K) (g : G) : Cut (colour P g) X K := by
  have e : largeOrbits (colour P g) X K = move g (largeOrbits P X K) := by
    ext y
    obtain ⟨z,rfl⟩ := (MulAction.bijective g).surjective y
    rw [memMove,inv_smul_smul]
    simp only [largeOrbits,mem_filter,mem_univ,patchTurn,moveCard]
  unfold Cut
  rw [e,moveCard]
  exact p

theorem smallOfNot (hx : x ∉ largeOrbits P X K) : ((patch P x).card:ℝ) ≤ K :=
  le_of_not_gt fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)

def fixedSet (X : Type*) [Fintype X] [MulAction G X] (g : G) :=
  univ.filter fun x : X => g • x = x

def Low (D : G → Prop) (X : Type*) [Fintype X] [MulAction G X] :=
  ∀ g, D g → ((fixedSet X g).card:ℝ) ≤ 1e-18*Fintype.card X

omit [Fintype G] in
theorem moved (hx : x ∉ fixedSet X a) : a • x ≠ x :=
  fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)

def squareBad (P : Subgroup G) (X : Type*) [Fintype X] [MulAction G X] (K : ℝ) (a b : G) :=
  largeOrbits P X K ∪ fixedSet X a ∪ fixedSet X b ∪ fixedSet X (a⁻¹*b)

theorem missingBad (h : x ∉ squareBad P X K a b) :
    ((patch P x).card:ℝ) ≤ K ∧ a • x ≠ x ∧ b • x ≠ x ∧ (a⁻¹*b) • x ≠ x := by
  simp only [squareBad,mem_union,not_or] at h
  exact ⟨smallOfNot h.1.1.1,moved h.1.1.2,moved h.1.2,moved h.2⟩

theorem cardU {Y : Type*} (A B : Finset Y) :
    ((A ∪ B).card:ℝ) ≤ A.card+(B.card:ℝ) := by exact_mod_cast card_union_le A B

theorem squareBadSmall (p : Cut P X K) (low : Low D X)
    (ha : D a) (hb : D b) (hab : D (a⁻¹*b)) :
    ((squareBad P X K a b).card:ℝ) ≤ 2e-12*Fintype.card X := by
  unfold squareBad
  unfold Cut at p
  let L := largeOrbits P X K
  let f := fixedSet X a
  let g := fixedSet X b
  let h := fixedSet X (a⁻¹*b)
  linarith only [p,low a ha,low b hb,low _ hab,cardU L f,cardU (L ∪ f) g,
    cardU (L ∪ f ∪ g) h,Nat.cast_nonneg (α:=ℝ) (Fintype.card X)]

theorem lowOfLarge {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : (n:ℝ)^(0.85:ℝ) ≤ 1e-18*n) : Low (admissible (H:=H)) (Fin n) := by
  intro g hg
  rw [Fintype.card_fin]
  exact hg.2.le.trans h

end Ten.Three
end

#print axioms Ten.Three.Cut.turn
#print axioms Ten.Three.lowOfLarge
