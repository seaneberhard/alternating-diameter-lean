import Batch.Alphabet

/-!
# Accounting for batches along a branch

Keep the newest batch open. Add the next pins to it if they fit.
Otherwise close it and open a new batch for those pins. Every batch
we close this way was using more than q minus M positions.
-/

open Finset Ten.LocalBreak ShortNormal
open scoped Classical
noncomputable section
namespace Pinned

variable {n a q M D j c : ℕ} {I : Slots n} {S : Set (A n)}

theorem allocate (X : Finset (Fin n)) (room : X.card ≤ a*q) :
    ∃ I : Slots n, I.length ≤ a ∧ Fits q I ∧ allPins I = X := by
  induction a generalizing X with
  | zero =>
    rw [zero_mul] at room
    exact ⟨[],le_rfl,by simp [Fits],(card_eq_zero.mp (by omega : X.card = 0)).symm⟩
  | succ a ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨Z,sub,size⟩ := exists_subset_card_eq (min_le_right q X.card)
    have budget : (X \ Z).card ≤ a*q := by
      rw [card_sdiff_of_subset sub]
      omega
    obtain ⟨I,k,cap,eq⟩ := ih _ budget
    refine ⟨Z::I,by simpa using k,?_,?_⟩
    · intro Y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · omega
      · exact cap _ mem
    rw [allPins,eq]
    ext x
    simp only [mem_union,mem_sdiff]
    have h : x ∈ Z → x ∈ X := fun hx => sub hx
    tauto

structure Node (n a q M D : ℕ) where
  older : Slots n
  now : Finset (Fin n)
  level : ℕ
  height : level ≤ 2*D
  prev : Fits q older
  free : now.card ≤ q
  paid : older.length*(q-M)+now.card ≤ a*q + level*M

namespace Node

def entries (p : Node n a q M D) := p.now :: p.older
def constraints (p : Node n a q M D) := allPins p.entries

theorem fits (p : Node n a q M D) : Fits q p.entries := by
  intro Y hy
  rcases List.mem_cons.mp hy with rfl|mem
  · exact p.free
  · exact p.prev _ mem

theorem count (p : Node n a q M D) (total : a*q+2*D*M < j*(q-M)) :
    p.entries.length ≤ j := by
  have h : p.older.length*(q-M) < j*(q-M) :=
    (le_trans (Nat.le_add_right _ _)
      (p.paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right M p.height) _))).trans_lt total
  exact Nat.lt_of_mul_lt_mul_right h

theorem beginAt (X : Finset (Fin n)) (room : X.card ≤ a*q) :
    ∃ p : Node n a q M D, p.level = 0 ∧ p.constraints = X := by
  obtain ⟨I,k,cap,eq⟩ := allocate X room
  have pay : I.length*(q-M)+(∅:Finset (Fin n)).card ≤ a*q+0*M := by
    simpa using Nat.mul_le_mul k (Nat.sub_le q M)
  exact ⟨⟨I,∅,0,Nat.zero_le _,cap,by simp,pay⟩,rfl,by simpa [constraints,entries,allPins] using eq⟩

theorem add (S : Set (A n)) (c : ℕ) (p : Node n a q M D) (h : p.level < 2*D)
    (sm : M ≤ q) (Y : Finset (Fin n)) (size : Y.card ≤ M) :
    ∃ z : Node n a q M D, z.level = p.level+1 ∧ z.constraints = p.constraints ∪ Y ∧
      Subgroup.closure (alpha S c z.entries) ≤ Subgroup.closure (alpha S c p.entries) := by
  by_cases openNow : (p.now ∪ Y).card ≤ q
  · have pay : p.older.length*(q-M)+(p.now ∪ Y).card ≤ a*q+(p.level+1)*M := by
      have cost := p.paid
      have u := card_union_le p.now Y
      rw [Nat.succ_mul]
      omega
    refine ⟨⟨p.older,p.now ∪ Y,p.level+1,h,p.prev,openNow,pay⟩,rfl,?_,
      Subgroup.closure_mono (widen subset_union_left)⟩
    simp only [constraints,entries,allPins]
    ext
    simp only [mem_union]
    tauto
  · have pay : p.entries.length*(q-M)+Y.card ≤ a*q+(p.level+1)*M := by
      have cost := p.paid
      have u := card_union_le p.now Y
      rw [entries,List.length_cons,Nat.succ_mul,Nat.succ_mul]
      omega
    refine ⟨⟨p.entries,Y,p.level+1,h,p.fits,size.trans sm,pay⟩,rfl,?_,Pinned.lower _ _⟩
    change allPins (Y::p.entries) = p.constraints ∪ Y
    rw [allPins,union_comm]
    rfl

#print axioms add
end Node
end Pinned
end

