import Structure.Rich
import Structure.Fixed

/-!
# A sequence of batches

The newest set of pins is placed first. At a new batch we allow up to c
letters from the preceding alphabet and then require fixation of the new
pins. Single letters always survive if they fix all the pins. The
subgroups generated along a branch decrease even when the alphabets do
not.
-/
open Finset Ten.LocalBreak ShortNormal
open scoped Classical
noncomputable section
namespace Pinned

abbrev Slots (n : ℕ) := List (Finset (Fin n))

variable {n c : ℕ} {X Y : Finset (Fin n)} {S T : Set (A n)} {g u : A n}
    {I J : Slots n} {d : Ten.Law.Gauge (A n)} {R : ℝ}

def allPins : Slots n → Finset (Fin n)
  | [] => ∅
  | X::I => X ∪ allPins I

def alpha (S : Set (A n)) (c : ℕ) : Slots n → Set (A n)
  | [] => S
  | X::I => {g | Path (alpha S c I) c g ∧ fixes g X}

theorem reverse (symm : ∀ g ∈ S, g⁻¹ ∈ S) (I : Slots n) :
    ∀ g ∈ alpha S c I, g⁻¹ ∈ alpha S c I := by
  induction I with
  | nil => exact symm
  | cons X I ih =>
    rintro g ⟨p,f⟩
    refine ⟨p.reverse ih,?_⟩
    intro z hz
    change g.val.symm z = z
    rw [Equiv.symm_apply_eq]
    exact (f z hz).symm

theorem oneLetter (pos : 1 ≤ c) (mem : g ∈ S)
    (pin : fixes g (allPins I)) : g ∈ alpha S c I := by
  induction I with
  | nil => exact mem
  | cons X I ih =>
    rw [allPins] at pin
    exact ⟨(Path.atom (ih (fun z hz => pin _ (mem_union.mpr (Or.inr hz))))).mono pos,
      fun z hz => pin _ (mem_union.mpr (Or.inl hz))⟩

theorem liftFix (Z : Set (Fin n)) (pointwise : ∀ g ∈ S, fixes g Z)
    (mem : u ∈ Subgroup.closure S) : fixes u Z := by
  intro z hz
  have le : Subgroup.closure S ≤ pin z :=
    (Subgroup.closure_le _).mpr (fun g hg => pointwise _ hg _ hz)
  exact le mem

theorem lower (X : Finset (Fin n)) (I : Slots n) :
    Subgroup.closure (alpha S c (X::I)) ≤ Subgroup.closure (alpha S c I) :=
  (Subgroup.closure_le _).mpr (fun _ h => h.1.mem)

theorem fixesAll (mem : g ∈ alpha S c I) : fixes g (allPins I) := by
  induction I generalizing g with
  | nil => intro z hz; exact (notMem_empty z hz).elim
  | cons X I ih =>
    rw [allPins]
    intro z hz
    exact (mem_union.mp hz).elim (fun t => mem.2 _ t)
      (fun t => liftFix _ (fun _ h => ih h) mem.1.mem _ t)

theorem widen (h : X ⊆ Y) : alpha S c (Y::I) ⊆ alpha S c (X::I) :=
  fun _ hg => ⟨hg.1,fun z hz => hg.2 z (h hz)⟩

theorem bounded (p : 0 ≤ R) (short : ∀ g ∈ S, d.dist g ≤ R) (mem : g ∈ alpha S c I) :
    d.dist g ≤ (c:ℝ)^I.length*R := by
  induction I generalizing g with
  | nil => simpa using short g mem
  | cons X I ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    exact mem.1.cost (fun _ h => ih h) (by positivity)

def points (X : Finset (Fin n)) (i : Fin X.card) : Fin n :=
  (X.equivFin.symm i).val

theorem lists {g : A n} : pins (points X) g ↔ fixes g X := by
  constructor
  · intro f z hz
    have h := f (X.equivFin ⟨z,hz⟩)
    simpa [points] using h
  · intro f i
    exact f _ (X.equivFin.symm i).property

theorem fibre_eq (X : Finset (Fin n)) (I : Slots n) :
    fibre (alpha S c I) c (points X) = alpha S c (X::I) := by
  ext g
  change (Path (alpha S c I) c g ∧ pins (points X) g) ↔ Path (alpha S c I) c g ∧ fixes g X
  rw [lists]

def Fits (q : ℕ) (I : Slots n) := ∀ X ∈ I, X.card ≤ q

theorem Fits.tail {q : ℕ} (fit : Fits q (X::I)) : Fits q I :=
  fun y hy => fit y (List.mem_cons_of_mem _ hy)

theorem Fits.card {q : ℕ} (fit : Fits q I) : (allPins I).card ≤ I.length*q := by
  induction I with
  | nil => simp [allPins]
  | cons X I ih =>
    rw [allPins,List.length_cons,Nat.succ_mul,add_comm (I.length*q)]
    exact (card_union_le _ _).trans (Nat.add_le_add (fit _ (by simp)) (ih fit.tail))

#print axioms bounded
#print axioms fixesAll
end Pinned
end

