import Ten.RowGroup

/-!
# Counting the possible cycle types

There are few distinct part sizes. Record each part size in use together
with its multiplicity. The resulting polynomial to the power O(√n)
is sufficient for the trace comparison.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Twist

theorem sparse {s : Multiset ℕ} {d : ℕ} (hs : s.sum ≤ d*d) :
    s.toFinset.card ≤ 2*d+1 := by
  let S := s.toFinset
  let L := S.filter (fun a => ¬a ≤ d)
  have small : (S.filter (fun a => a ≤ d)).card ≤ d+1 := by
    rw [← card_range (d+1)]
    exact card_le_card fun a ha => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
  have hS : ∑ i ∈ S, i ≤ s.sum := by
    have e : ∑ i ∈ S, i = s.dedup.sum := by simp [Finset.sum,S,Multiset.toFinset]
    rw [e]
    obtain ⟨b,hb⟩ := exists_add_of_le (Multiset.dedup_le s)
    exact (Nat.le_add_right _ b.sum).trans_eq (by rw [← Multiset.sum_add,← hb])
  have large : L.card * (d+1) ≤ d * (d+1) := by
    calc
      _ = ∑ _ ∈ L, (d+1) := by simp
      _ ≤ ∑ i ∈ L, i := sum_le_sum fun i hi => Nat.lt_of_not_ge (mem_filter.mp hi).2
      _ ≤ ∑ i ∈ S, i := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := hS.trans (hs.trans (Nat.mul_le_mul_left _ (by omega)))
  have e := card_filter_add_card_filter_not (s:=S) (fun i => i ≤ d)
  have h := Nat.le_of_mul_le_mul_right large (Nat.succ_pos d)
  change _ + L.card = _ at e
  change S.card ≤ _
  omega

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem type_size (s : Types U) :
    s.val.sum ≤ Fintype.card U ∧ s.val.card ≤ Fintype.card U := by
  obtain ⟨p,hp⟩ := s.property
  rw [← hp]
  refine ⟨p.sum_cycleType_le,le_trans ?_ p.sum_cycleType_le⟩
  simpa using Multiset.sum_map_le_sum (s:=p.cycleType) (fun _ => 1)
    (fun _ h => le_trans (by decide : 1 ≤ 2) (Perm.two_le_of_mem_cycleType h))

abbrev Sheet (n d : ℕ) := Fin (2*d+1) → Fin (n+1) × Fin (n+1)

theorem record {n d : ℕ} (hn : Fintype.card U ≤ n) (hd : n ≤ d*d) (s : Types U) :
    ∃ f : Sheet n d, ∀ a b : ℕ, 0 < b →
      (s.val.count a = b ↔ ∃ i, (f i).1.val = a ∧ (f i).2.val = b) := by
  let S := s.val.toFinset
  have h := (type_size s).1.trans hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=↥S) (β:=Fin (2*d+1)) (by simpa using sparse (h.trans hd))
  let v : S → Fin (n+1) × Fin (n+1) := fun a =>
    (⟨a.val, Nat.lt_succ_of_le ((Multiset.le_sum_of_mem
        (Multiset.mem_toFinset.mp a.property)).trans h)⟩,
     ⟨s.val.count a.val, Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans
        ((type_size s).2.trans hn))⟩)
  let f : Sheet n d := fun i =>
    if h : ∃ a, e a = i then v h.choose else (0,0)
  refine ⟨f,fun a b hb => ⟨fun hh => ?_,?_⟩⟩
  · let x : S := ⟨a,Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hh ▸ hb))⟩
    have h' : ∃ y, e y = e x := ⟨x,rfl⟩
    refine ⟨e x,?_⟩
    dsimp only [f]
    rw [dite_eq_left h',e.injective h'.choose_spec]
    exact ⟨rfl,hh⟩
  · rintro ⟨i,h1,h2⟩
    dsimp only [f] at h1 h2
    split at h2
    · rename_i h'
      rw [dite_eq_left h'] at h1
      rw [← h1, ← h2]
    · exact False.elim ((Nat.ne_of_gt hb) h2.symm)

theorem type_bound (U : Type*) [Fintype U] [DecidableEq U] {n d : ℕ}
    (hn : Fintype.card U ≤ n) (hd : n ≤ d*d) :
    Fintype.card (Types U) ≤ (n+1) ^ (2 * (2*d+1)) := by
  choose f hf using record hn hd
  have inj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro a
    have h' (b : ℕ) (hb : 0 < b) : s.val.count a = b ↔ t.val.count a = b := by
      rw [hf s a b hb,hf t a b hb,h]
    rcases Nat.eq_zero_or_pos (s.val.count a) with hs|hs
    · rcases Nat.eq_zero_or_pos (t.val.count a) with ht|ht
      · exact hs.trans ht.symm
      · exact (h' _ ht).mpr rfl
    · exact ((h' _ hs).mp rfl).symm
  simpa [Sheet,Fintype.card_fun, pow_mul,sq] using Fintype.card_le_of_injective _ inj

end Ten.Twist

#print axioms Ten.Twist.type_bound
