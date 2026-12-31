import Ten.AbelianCoordinates

/-!
# Unordered cubes and their unions

The families include degenerate cubes. When extracting a witness
we separately check that every doubling added the full number of
points. This gives simple bounds for unions of prescribed size.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    {P Q : Subgroup G} {x y : X} {a b : G} {S T : Finset X}

def extensions (P : Subgroup G) (S : Finset X) :=
  univ.image (fun a : P => enlarge a.val S)

theorem memExtensions : T ∈ extensions P S ↔ ∃ a ∈ P, enlarge a S = T := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact ⟨_,a.prop,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact mem_image.mpr ⟨⟨a,ha⟩,mem_univ _,rfl⟩

def tiles (P : Subgroup G) (x : X) : ℕ → Finset (Finset X)
  | 0 => {{x}}
  | d+1 => (tiles P x d).biUnion (extensions P)

variable {d k : ℕ}

theorem tilesStep (s : S ∈ tiles P x d) (ha : a ∈ P) :
    enlarge a S ∈ tiles P x (d+1) := by
  rw [tiles]
  exact mem_biUnion.mpr ⟨S,s,memExtensions.mpr ⟨_,ha,rfl⟩⟩

theorem tilesInside (s : S ∈ tiles P x d) : S ⊆ patch P x := by
  induction d generalizing S with
  | zero =>
    rw [tiles,mem_singleton] at s
    rw [s,singleton_subset_iff]
    exact patchSelf P x
  | succ d ih =>
    rw [tiles] at s
    obtain ⟨T,hT,h⟩ := mem_biUnion.mp s
    obtain ⟨a,ha,rfl⟩ := memExtensions.mp h
    intro y hy
    rcases mem_union.mp hy with hin|hin
    · exact ih hT hin
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hin
    exact patchStable ha _ _ (ih hT hz)

theorem tileTurn (s : S ∈ tiles P x d) (a : G) :
    move a S ∈ tiles (colour P a) (a • x) d := by
  induction d generalizing S with
  | zero =>
    rw [tiles,mem_singleton] at s
    simp [s,tiles,move]
  | succ d ih =>
    rw [tiles] at s
    obtain ⟨T,hT,h⟩ := mem_biUnion.mp s
    obtain ⟨b,hb,rfl⟩ := memExtensions.mp h
    rw [turnEnlarge]
    exact tilesStep (ih hT) ⟨b,hb,rfl⟩

theorem extensionsCard (p : Ab2 P) (s : S ⊆ patch P x) :
    (extensions P S).card ≤ (patch P x).card := by
  let F (y : X) := if h : y ∈ patch P x then enlarge (memPatch.mp h).choose S else ∅
  apply card_le_card_of_surjOn F
  intro T hT
  obtain ⟨a,ha,rfl⟩ := memExtensions.mp hT
  have h : a • x ∈ patch P x := memPatch.mpr ⟨_,ha,rfl⟩
  refine ⟨_,h,?_⟩
  rw [show F (a • x) = enlarge (memPatch.mp h).choose S from dite_eq_left h]
  unfold enlarge
  congr 1
  obtain ⟨hb,e⟩ := (memPatch.mp h).choose_spec
  exact image_congr fun y hy => p.agree hb ha e (s hy)

theorem tilesCard (p : Ab2 P) (x : X) (d : ℕ) :
    (tiles P x d).card ≤ (patch P x).card ^ d := by
  induction d with
  | zero => simp [tiles]
  | succ d ih =>
    rw [tiles,pow_succ]
    exact (card_biUnion_le_card_mul (tiles P x d) (extensions P) (patch P x).card
      (fun _ h => extensionsCard p (tilesInside h))).trans
      (Nat.mul_le_mul_right _ ih)

omit [Group G] [Fintype G] [MulAction G X] in
theorem unionBound [DecidableEq X] {I : Type*} (s : Finset I) (f : I → Finset X) (K : ℝ)
    (h : ∀ i ∈ s, ((f i).card:ℝ) ≤ K) :
    ((s.biUnion f).card:ℝ) ≤ s.card*K := by
  have e := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at e
  exact le_trans (by exact_mod_cast (card_biUnion_le (s:=s) (t:=f))) e

variable [Fintype X] {K : ℝ}

def shapes (P : Subgroup G) (X : Type*) [Fintype X] [MulAction G X] (K : ℝ) (d : ℕ) :=
  (univ.filter fun x : X => ((patch P x).card:ℝ) ≤ K).biUnion fun x => tiles P x d

theorem memShapes :
    S ∈ shapes P X K d ↔ ∃ x, ((patch P x).card:ℝ) ≤ K ∧ S ∈ tiles P x d := by
  simp only [shapes,mem_biUnion,mem_filter,mem_univ,true_and]

theorem shapesCard (p : Ab2 P) (K : ℝ) (d : ℕ) (hk : 0 ≤ K) :
    ((shapes P X K d).card:ℝ) ≤ Fintype.card X*K^d := by
  unfold shapes
  let E := univ.filter fun x : X => ((patch P x).card:ℝ) ≤ K
  refine (unionBound E (fun x => tiles P x d) (K^d) ?_).trans ?_
  · intro x hx
    have h := (mem_filter.mp hx).2
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg (patch P x).card) h d)
    exact_mod_cast tilesCard p x d
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ E)) (pow_nonneg hk _)

theorem shapeTurn (s : S ∈ shapes P X K d) (a : G) :
    move a S ∈ shapes (colour P a) X K d := by
  obtain ⟨x,hx,t⟩ := memShapes.mp s
  refine memShapes.mpr ⟨a • x,?_,tileTurn t a⟩
  rwa [patchTurn,moveCard]

end Ten.Three
end

#print axioms Ten.Three.shapesCard
#print axioms Ten.Three.shapeTurn
