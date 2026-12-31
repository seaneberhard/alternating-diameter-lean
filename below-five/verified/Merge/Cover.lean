import Merge.Weight

/-!
# Choosing disjoint components and a total of at least b

We may take one representative from each component meeting a target.
With components of size at most b we can stop as soon as the total
reaches b. The resulting size is at most 2b.
-/

open Finset
open scoped Classical
namespace WeightedTree

variable {α ι : Type*} {C : α → Finset α} {b : ℕ}

def partition (C : α → Finset α) :=
  (∀ x, x ∈ C x) ∧ ∀ x y, y ∈ C x → C y = C x

theorem partition.split (p : partition C) (T : Finset α) :
    ∃ I ⊆ T, (I:Set α).PairwiseDisjoint C ∧ T ⊆ I.biUnion C := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp,empty_subset _⟩
  | @insert x T hx ih =>
    obtain ⟨I,old,dist,cover⟩ := ih
    by_cases hit : x ∈ I.biUnion C
    · exact ⟨I,old.trans (subset_insert _ _),dist,insert_subset hit cover⟩
    have sep (y : α) (hy : y ∈ I) : Disjoint (C x) (C y) := by
      rw [disjoint_left]
      intro z zx zy
      have same := (p.2 y z zy).symm.trans (p.2 x z zx)
      exact hit (mem_biUnion.mpr ⟨y,hy,by rw [same];exact p.1 x⟩)
    refine ⟨insert x I,insert_subset_insert x old,?_,?_⟩
    · intro a ha b hb ne
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · exact (ne rfl).elim
      · exact sep b hb'
      · exact (sep a ha').symm
      · exact dist ha' hb' ne
    · rw [biUnion_insert]
      exact insert_subset (mem_union.mpr (Or.inl (p.1 x))) (cover.trans subset_union_right)

theorem quota (I : Finset ι) (w : ι → ℕ) (small : ∀ i ∈ I, w i ≤ b)
    (large : b ≤ ∑ i ∈ I, w i) :
    ∃ J ⊆ I, b ≤ ∑ i ∈ J, w i ∧ (∑ i ∈ J, w i) ≤ 2*b := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,large,by simp⟩
  | @insert i I hi ih =>
    by_cases enough : b ≤ ∑ j ∈ I, w j
    · obtain ⟨J,sub,low,up⟩ := ih (fun j hj => small _ (mem_insert_of_mem hj)) enough
      exact ⟨J,sub.trans (subset_insert _ _),low,up⟩
    refine ⟨insert i I,Subset.rfl,large,?_⟩
    rw [sum_insert hi]
    have h := small i (mem_insert_self _ _)
    omega

theorem partition.many (p : partition C) (T : Finset α)
    (wide : b ≤ T.card) (small : ∀ i ∈ T, (C i).card ≤ b) :
    ∃ I ⊆ T, b ≤ (I.biUnion C).card ∧ (∑ i ∈ I, (C i).card) ≤ 2*b := by
  obtain ⟨J,sub,sep,cover⟩ := p.split T
  have enough := wide.trans ((card_le_card cover).trans card_biUnion_le)
  obtain ⟨I,part,low,up⟩ := quota J (fun i => (C i).card) (fun i hi => small _ (sub hi)) enough
  have dis : (I:Set α).PairwiseDisjoint C := fun _ hi _ hj ne => sep (part hi) (part hj) ne
  exact ⟨I,part.trans sub,by rwa [card_biUnion dis],up⟩

theorem charge {I : Finset ι} {A B : ι → Finset α} {X : Finset α}
    (sep : (I:Set ι).PairwiseDisjoint A) (sm : ∀ i ∈ I, B i ⊆ A i)
    (inside : ∀ i ∈ I, B i ⊆ X) : (∑ i ∈ I, (B i).card) ≤ X.card := by
  have d : (I:Set ι).PairwiseDisjoint B := by
    intro i hi j hj ne
    exact Disjoint.mono (sm _ hi) (sm _ hj) (sep hi hj ne)
  rw [← card_biUnion d]
  exact card_le_card (biUnion_subset.mpr inside)

#print axioms partition.many
#print axioms charge
end WeightedTree

