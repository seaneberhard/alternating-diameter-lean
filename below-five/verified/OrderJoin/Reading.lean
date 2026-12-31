import Structure.Relative

/-!
# Reading a set of permutations in two orders

At a given position i, the transcript of earlier answers determines a
representative permutation. Use it to translate the next answer into
the list of possible values of a quotient fixing those earlier positions.
The set of permutations need not be a group.
-/
open Finset Equiv
open scoped Classical
noncomputable section
namespace TwoReadings
variable {Ω : Type*} [Fintype Ω] {X : Finset (Perm Ω)} {R : Ω → Ω → Prop} {i : Ω}

def answers (R : Ω → Ω → Prop) (i : Ω) (u : Perm Ω) : Ω → Option Ω :=
  fun j => if R j i then some (u j) else none

def choices (X : Finset (Perm Ω)) (R : Ω → Ω → Prop) (i : Ω) : Finset Ω :=
  univ.filter fun z => ∃ u ∈ X, ∃ v ∈ X, (∀ j, R j i → (u⁻¹*v) j = j) ∧ (u⁻¹*v) i = z

theorem mem_choices {z : Ω} : z ∈ choices X R i ↔
    ∃ u ∈ X, ∃ v ∈ X, (∀ j, R j i → (u⁻¹*v) j = j) ∧ (u⁻¹*v) i = z :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem self (ne : X.Nonempty) : i ∈ choices X R i := by
  obtain ⟨u,hu⟩ := ne
  exact mem_choices.mpr ⟨u,hu,u,hu,by simp⟩

def pick (X : Finset (Perm Ω)) (R : Ω → Ω → Prop) (i : Ω) (a : Ω → Option Ω) : Perm Ω :=
  if h : ∃ u ∈ X, answers R i u = a then Classical.choose h else 1

theorem chooseGood (u : X) :
    pick X R i (answers R i u.val) ∈ X ∧
    answers R i (pick X R i (answers R i u.val)) = answers R i u.val := by
  have h : ∃ v ∈ X, answers R i v = answers R i u.val := ⟨_,u.property,rfl⟩
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec h

def record (X : Finset (Perm Ω)) (R : Ω → Ω → Prop) (u : X)
    (i : Ω) : choices X R i := by
  let v := pick X R i (answers R i u.val)
  have h := chooseGood (R:=R) (i:=i) u
  refine ⟨(v⁻¹*u.val) i,mem_choices.mpr ⟨v,h.1,u.val,u.property,?_,rfl⟩⟩
  intro j hj
  change v.symm (u.val j) = j
  rw [Equiv.symm_apply_eq]
  have e : answers R i v j = answers R i u.val j := congrFun h.2 j
  simpa [answers,hj] using e.symm

def first (R : Ω → Ω → Prop) :=
  ∀ Y : Finset Ω, Y.Nonempty → ∃ i ∈ Y, ∀ j ∈ Y, ¬R j i

theorem injection (h : first R) : Function.Injective (record X R) := by
  intro u v eq
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_contra ne
  let Y := univ.filter fun i => u.val i ≠ v.val i
  have n : Y.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨i,hi,earlier⟩ := h Y n
  have same : answers R i u.val = answers R i v.val := by
    funext j
    by_cases a : R j i
    · have e : u.val j = v.val j := by
        by_contra b
        exact earlier j (mem_filter.mpr ⟨mem_univ _,b⟩) a
      simp [answers,e]
    · simp [answers,a]
  have e := congrArg Subtype.val (congrFun eq i)
  change (pick X R i (answers R i u.val)).symm (u.val i) =
    (pick X R i (answers R i v.val)).symm (v.val i) at e
  rw [same] at e
  exact (mem_filter.mp hi).2 ((pick X R i (answers R i v.val)).symm.injective e)

theorem encode (X : Finset (Perm Ω)) (h : first R) :
    X.card ≤ ∏ i, (choices X R i).card := by
  have t := Fintype.card_le_of_injective _ (injection (X:=X) h)
  simpa only [Fintype.card_coe,Fintype.card_pi] using t

section
variable [LinearOrder Ω]

def left (X : Finset (Perm Ω)) := choices X (fun j i => i < j)
def right (X : Finset (Perm Ω)) := choices X (fun j i => j < i)

theorem both (X : Finset (Perm Ω)) :
    X.card^2 ≤ ∏ i, (left X i).card * (right X i).card := by
  have hl : first (fun j i : Ω => i < j) := by
    intro Y ne
    obtain ⟨x,hx,hi⟩ := exists_max_image Y id ne
    exact ⟨x,hx,fun y hy => not_lt.mpr (hi y hy)⟩
  have hr : first (fun j i : Ω => j < i) := by
    intro Y ne
    obtain ⟨x,hx,hi⟩ := exists_min_image Y id ne
    exact ⟨x,hx,fun y hy => not_lt.mpr (hi y hy)⟩
  rw [prod_mul_distrib,pow_two]
  exact Nat.mul_le_mul (encode X hl) (encode X hr)

#print axioms both
end
end TwoReadings
end

