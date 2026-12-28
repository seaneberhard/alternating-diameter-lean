import Six.NestSparse
import Six.NestUnitLetters

/-!
# Encoding by the first uses of oriented unit jumps

Paper.tex lines 1879–1886. A repeated signed jump, in either direction,
has a known target. At a first visit, record the original position of the
target only when it has appeared before. The number of such records pays
for both the complete cycles and the tours with two nonunit jumps.
-/

noncomputable section
open Classical Finset
namespace Six.NestEncoding
open NestPattern NestBranch NestGraph NestUnitSize

variable {q r b : ℕ} [NeZero q] {s : Script q} {P P' : Pattern r q} {x : Pos r q}

def roots (r q : ℕ) [NeZero q] := univ.filter fun x : Pos r q => x.2 = 0

def doubles (s : Script q) (r : ℕ) := univ.filter fun x : Pos r q =>
  x.2 ≠ 0 ∧ ¬(jump s x=1 ∨ jump s x= -1)

def uses (s : Script q) (P : Pattern r q) :=
  first s P ∪ roots r q ∪ doubles s r

def seen (P : Pattern r q) := univ.filter fun x : Pos r q => label P x = x

def notes (s : Script q) (P : Pattern r q) :=
  (uses s P \ seen P).image fun x => (x,label P x)

lemma root_count : (roots r q).card ≤ r := by
  have sub : roots r q ⊆ univ.image (fun a : Fin r => (a, (0 : Fin q))) := by
    intro x hx
    exact mem_image.mpr ⟨x.1, mem_univ _, Prod.ext rfl (mem_filter.mp hx).2.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

lemma follow (real : Realised s P) (real' : Realised s P') (miss : x ∉ uses s P)
    (ih : ∀ z, tick z < tick x → label P z = label P' z) :
    ∃ y, tick y < tick x ∧ label P x = label P y ∧ label P' x = label P' y := by
  have hn : x.2 ≠ 0 := fun e =>
    miss (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)))
  have hu : jump s x = 1 ∨ jump s x = -1 := by
    by_contra ne
    exact miss (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn,ne⟩))
  have no : x ∉ first s P := fun e => miss (mem_union_left _ (mem_union_left _ e))
  rw [mem_first, and_iff_right hn,and_iff_right hu,not_not] at no
  obtain ⟨y,hy,lt,hc,⟨h,e⟩|⟨h,e⟩⟩ := no
  · refine ⟨y,lt,(valid s P real).signed x y hc h e,?_⟩
    rw [ih _ (prev_lt hn),ih _ ((prev_lt hy).trans lt)] at e
    exact (valid s P' real').signed x y hc h e
  · refine ⟨prev y,(prev_lt hy).trans lt,NestUnitLetters.forced real hc h e,?_⟩
    rw [ih _ (prev_lt hn),ih _ lt] at e
    exact NestUnitLetters.forced real' hc h e

lemma included (real : Realised s P) : seen P ⊆ uses s P := by
  intro x hx
  by_contra miss
  obtain ⟨y,lt,e,_⟩ := follow real real miss (fun _ _ => rfl)
  rw [(mem_filter.mp hx).2] at e
  exact (lt_of_le_of_lt (label_le P y) lt).ne (congrArg tick e.symm)


lemma lookup (eq : notes s P = notes s P') (used : x ∈ uses s P) (hm : x ∉ seen P) :
    label P x = label P' x := by
  have a : (x,label P x) ∈ notes s P' := eq ▸ mem_image_of_mem _ (mem_sdiff.mpr ⟨used,hm⟩)
  obtain ⟨y,_,e⟩ := mem_image.mp a
  obtain ⟨rfl,ee⟩ := Prod.mk.inj e
  exact ee.symm

lemma recover (real : Realised s P) (real' : Realised s P') (eq : notes s P = notes s P') :
    P = P' := by
  have same (x : Pos r q) : label P x = label P' x := by
    induction x using (measure tick).wf.induction with
    | h x ih =>
      by_cases mx : x ∈ uses s P
      · by_cases mx' : x ∈ uses s P'
        · by_cases h : x ∈ seen P
          · by_cases h' : x ∈ seen P'
            · exact (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
            · exact (lookup eq.symm mx' h').symm
          · exact lookup eq mx h
        · obtain ⟨y,lt,e,e'⟩ := follow real' real mx' (fun y h => (ih y h).symm)
          exact e'.trans ((ih y lt).trans e.symm)
      · obtain ⟨y,lt,e,e'⟩ := follow real real' mx ih
        exact e.trans ((ih y lt).trans e'.symm)
  apply Setoid.ext
  intro x y
  rw [← label_eq, ← label_eq, same x,same y]


theorem count (s : Script q) (hr : r ≤ 2) (hb : 0 < b)
    (T : Finset (Pattern r q))
    (h : ∀ P ∈ T, Realised s P ∧ (first s P).card + r +
      (univ.filter (fun x : Pos r q => x.2 ≠ 0 ∧ ¬(jump s x=1 ∨ jump s x= -1))).card ≤
        E P + 6*b) : T.card ≤ (4*q)^(12*b) := by
  refine NestSparse.count hr hb T (notes s) ?_
    (fun P hP Q hQ => recover (h P hP).1 (h Q hQ).1)
  intro P hP
  apply card_image_le.trans
  rw [card_sdiff_of_subset (included (h P hP).1)]
  have hc : (seen P).card = E P := NestUnitLetters.letters_card P
  have hu : (uses s P).card ≤ (first s P).card + r + (doubles s r).card :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl root_count)) le_rfl)
  have t := hu.trans (h P hP).2
  omega

end Six.NestEncoding
#print axioms Six.NestEncoding.count
