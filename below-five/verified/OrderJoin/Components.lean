import OrderJoin.Density
import OrderJoin.Images

/-!
# The components of the marked triples

When two marked triples meet at i, any pair of distinct neighbours can
be completed to a marked triple with i. In particular, lying in a common
marked triple, allowing equality, is already an equivalence relation.
-/
open Finset Equiv ShortNormal
open scoped Classical
noncomputable section
namespace TwoReadings
variable {Ω : Type*} {i a b p q : Ω} {X : Finset (Perm Ω)}

theorem Mark.cross (l : Mark X i a b) (r : Mark X i p q) (ap : a ≠ p) : Mark X i a p := by
  by_cases bp : b=p
  · subst p
    exact l
  by_cases aq : a=q
  · subst q
    exact r.inv
  have t := l.bySpin r
  rw [spin_first r.ia r.ab,spin_fixed l.ia.symm ap aq] at t
  by_cases bq : b=q
  · subst q
    rw [spin_last r.ib r.ab] at t
    exact t.rot.rot.inv
  rw [spin_fixed l.ib.symm bp bq] at t
  have u := t.bySpin l.inv
  rw [spin_fixed r.ia.symm (Ne.symm bp) ap.symm,spin_last l.ia l.ab.symm,spin_second] at u
  exact u.rot

def Link (X : Finset (Perm Ω)) (i a : Ω) : Prop := i=a ∨ ∃ b, Mark X i a b

theorem Link.refl (X : Finset (Perm Ω)) (i : Ω) : Link X i i := Or.inl rfl

theorem Link.symm (h : Link X i a) : Link X a i := by
  rcases h with e|⟨b,t⟩
  · exact Or.inl e.symm
  exact Or.inr ⟨b,t.rot.inv⟩

theorem Link.complete (s : Link X i a) (t : Link X i b) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    Mark X i a b := by
  obtain ⟨_,p⟩ := Or.resolve_left s ia
  obtain ⟨_,q⟩ := Or.resolve_left t ib
  exact p.cross q ab

theorem Link.trans (s : Link X i a) (t : Link X a b) : Link X i b := by
  by_cases ia : i=a
  · rwa [ia]
  by_cases ab : a=b
  · rwa [← ab]
  by_cases ib : i=b
  · exact Or.inl ib
  exact Or.inr ⟨a,(s.symm.complete t (Ne.symm ia) ab ib).rot⟩

variable [Fintype Ω]

def part (X : Finset (Perm Ω)) (i : Ω) := univ.filter (Link X i)

theorem part_iff : a ∈ part X i ↔ Link X i a :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem in_part (X : Finset (Perm Ω)) (i : Ω) : i ∈ part X i :=
  part_iff.mpr (Link.refl _ _)

theorem same_part (ha : a ∈ part X i) : part X a = part X i := by
  ext z
  rw [part_iff,part_iff]
  exact ⟨(part_iff.mp ha).trans,(part_iff.mp ha).symm.trans⟩

theorem near_subset : near X i ⊆ part X i := by
  intro a ha
  apply part_iff.mpr
  rcases mem_near.mp ha with e|⟨b,u,v,w,p⟩
  · exact Or.inl e
  exact Or.inr ⟨b,Mark.start u v w p⟩

theorem part_big (h : i ∈ wide X) :
    Fintype.card Ω ^ 2 < (part X i).card^3 :=
  (wide_iff.mp h).trans_le (Nat.pow_le_pow_left (card_le_card near_subset) _)

theorem internal (hi : i ∈ part X p) (ha : a ∈ part X p) (hb : b ∈ part X p)
    (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    Path (alphabet X) (2*Fintype.card Ω^3+8) (spin i a b) := by
  rw [← same_part hi] at ha hb
  exact ((part_iff.mp ha).complete (part_iff.mp hb) ia ib ab).short

#print axioms part_big
#print axioms internal
end TwoReadings
end
