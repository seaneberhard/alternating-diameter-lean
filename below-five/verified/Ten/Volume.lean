import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Solvable

open Finset Subgroup
namespace Ten.Volume

/-! Binary products and generation bounds in the volume argument.  Only the last
cardinality estimate uses commutativity of the image.  Lengths are measured in
the original group, even when generation is tested in a quotient. -/

variable {G H : Type*} [Group G]

def Separated (s : Finset G) : Prop :=
  ∀ x ∈ s, ∃ N : Subgroup G, x ∉ N ∧ ∀ y ∈ s, y ≠ x → y ∈ N

theorem Separated.sub {s t : Finset G} (hs : Separated s) (ht : t ⊆ s) :
    Separated t := by
  intro x hx
  obtain ⟨N, hn, hall⟩ := hs x (ht hx)
  exact ⟨N, hn, fun y hy => hall y (ht hy)⟩

variable (ℓ : G → ℕ) (hz : ℓ 1 = 0) (hm : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)

include hz hm in
theorem binary (s : Finset G) (hs : Separated s) {r : ℕ} (hr : ∀ x ∈ s, ℓ x ≤ r) :
    ∃ p : Finset G, p.card = 2 ^ s.card ∧
      ∀ x ∈ p, x ∈ closure (↑s : Set G) ∧ ℓ x ≤ s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{1}, by simp, ?_⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact ⟨one_mem _, by simp [hz]⟩
  | @insert a s ha ih =>
    have hi : s ⊆ insert a s := Finset.subset_insert _ _
    obtain ⟨p, hc, hp⟩ := ih (hs.sub hi) (fun x hx => hr _ (hi hx))
    obtain ⟨N, hn, hall⟩ := hs a (Finset.mem_insert_self _ _)
    have hN : closure (↑s : Set G) ≤ N := by
      apply (Subgroup.closure_le _).2
      intro x hx
      exact hall x (hi hx) (fun e => ha (e ▸ hx))
    have hinc : closure (↑s : Set G) ≤ closure (↑(insert a s) : Set G) :=
      closure_mono (Finset.coe_subset.mpr hi)
    let f : G → G := fun x => a * x
    have hd : Disjoint p (p.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      have heq : f y ∈ N := hN (hp _ hx).1
      have ht := N.mul_mem heq (N.inv_mem (hN (hp y hy).1))
      exact hn (by simpa [f] using ht)
    have hinj : Function.Injective f := fun _ _ h => mul_left_cancel h
    refine ⟨p ∪ p.image f, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hinj, hc,
          Finset.card_insert_of_notMem ha, pow_succ, Nat.mul_two]
    · intro x hx
      rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
      rcases Finset.mem_union.mp hx with h | h
      · exact ⟨hinc (hp _ h).1, (hp _ h).2.trans (Nat.le_add_right _ _)⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
        have haz : a ∈ closure (↑(insert a s) : Set G) :=
          subset_closure (Finset.mem_insert_self _ _)
        exact ⟨Subgroup.mul_mem _ haz (hinc (hp y hy).1), (hm a y).trans
          ((Nat.add_le_add (hr _ (Finset.mem_insert_self _ _)) (hp y hy).2).trans
             (Nat.add_comm _ _).le)⟩

include hz hm in
theorem fewer (s : Finset G) (hs : Separated s) {r h : ℕ}
    (hr : ∀ x ∈ s, ℓ x ≤ r)
    (vol : ∀ p : Finset G, (∀ x ∈ p, ℓ x ≤ h * r) → p.card < 2 ^ h) :
    s.card < h := by
  by_contra! he
  obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq he
  obtain ⟨p, he, hp⟩ := binary ℓ hz hm t (hs.sub ht) (fun _ hx => hr _ (ht hx))
  rw [hc] at he hp
  exact (vol p (fun _ h => (hp _ h).2)).ne he

section Quotient

/- The small ball rules out even a long *irredundant* list of lifts.
The quotient need not inherit a length function. -/
include hz hm in
theorem short_lifts [Group H] (f : G →* H) (s : Finset G) {r h : ℕ}
    (hg : closure (f '' (↑s : Set G)) = ⊤) (hr : ∀ x ∈ s, ℓ x ≤ r)
    (vol : ∀ p : Finset G, (∀ x ∈ p, ℓ x ≤ h * r) → p.card < 2 ^ h) :
    ∃ t ⊆ s, closure (f '' (↑t : Set G)) = ⊤ ∧ t.card < h := by
  classical
  let b := s.powerset.filter (fun (t : Finset G) => closure (f '' (↑t : Set G)) = ⊤)
  have hb : s ∈ b := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), hg⟩
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image b Finset.card ⟨s,hb⟩
  have hts : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have htgen : closure (f '' (↑t : Set G)) = ⊤ := (Finset.mem_filter.mp ht).2
  refine ⟨t, hts, htgen, fewer ℓ hz hm t ?_ (fun y hy => hr _ (hts hy)) vol⟩
  intro x hx
  let Q := closure (f '' (↑(t.erase x) : Set G))
  have hy : ∀ y ∈ t, y ≠ x → y ∈ Q.comap f :=
    fun y he hne => show f y ∈ Q from subset_closure ⟨y,Finset.mem_erase.mpr ⟨hne,he⟩,rfl⟩
  refine ⟨Q.comap f, ?_, hy⟩
  intro hi
  have htq : closure (f '' (↑t : Set G)) ≤ Q := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨y,hey,rfl⟩
    by_cases e : y = x
    · subst y
      exact hi
    · exact hy y hey e
  have htq' : Q = ⊤ := top_unique (htgen ▸ htq : ⊤ ≤ Q)
  have he : t.erase x ∈ b :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.Subset.trans (Finset.erase_subset _ _) hts), htq'⟩
  exact (Finset.card_erase_lt_of_mem hx).not_ge (hmin _ he)

variable [CommGroup H] [Finite H]

theorem sup_size (P Q : Subgroup H) :
    Nat.card ↥(P ⊔ Q : Subgroup H) ≤ Nat.card P * Nat.card Q := by
  let f : (P × Q) → ↥(P ⊔ Q : Subgroup H) := fun z =>
    ⟨z.1.val * z.2.val, Subgroup.mem_sup.mpr ⟨_, z.1.property, _, z.2.property, rfl⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  intro u
  obtain ⟨x,hx,y,hy,he⟩ := Subgroup.mem_sup.mp u.property
  exact ⟨(⟨x,hx⟩,⟨y,hy⟩),Subtype.ext he⟩

theorem abelian_size (f : G →* H) (s : Finset G) {m : ℕ}
    (ho : ∀ x ∈ s, orderOf (f x) ≤ m) :
    Nat.card ↥(closure (f '' (↑s : Set G))) ≤ m ^ s.card := by
  classical
  let : Fintype H := Fintype.ofFinite H
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, Subgroup.closure_empty, Subgroup.card_bot,
      Finset.card_empty, pow_zero]
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, Subgroup.closure_union,
          ← Subgroup.zpowers_eq_closure, Finset.card_insert_of_notMem ha, pow_succ']
    apply (sup_size _ _).trans
    apply Nat.mul_le_mul
    · rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
      exact ho a (Finset.mem_insert_self _ _)
    · exact ih (fun x hx => ho x (Finset.mem_insert_of_mem hx))

include hz hm in
theorem layer (f : G →* H) (s : Finset G) {m r h : ℕ} (hmpos : 0 < m)
    (hg : closure (f '' (↑s : Set G)) = ⊤) (hr : ∀ x ∈ s, ℓ x ≤ r)
    (ho : ∀ x ∈ s, orderOf (f x) ≤ m)
    (vol : ∀ p : Finset G, (∀ x ∈ p, ℓ x ≤ h * r) → p.card < 2 ^ h) :
    Nat.card H ≤ m ^ h := by
  obtain ⟨t,ht,hg',hc⟩ := short_lifts ℓ hz hm f s hg hr vol
  have he := abelian_size f t fun x hx => ho x (ht hx)
  rw [hg', Subgroup.card_top] at he
  exact he.trans (Nat.pow_le_pow_right hmpos hc.le)

end Quotient

/- Summing the layer bounds in logarithmic form amounts to multiplying
the successive indices. -/
theorem derived_index {b j : ℕ}
    (hb : ∀ i < j, (Subgroup.derivedSeries G (i+1)).relIndex
      (Subgroup.derivedSeries G i) ≤ b) :
    Nat.card (G ⧸ Subgroup.derivedSeries G j) ≤ b ^ j := by
  rw [← Subgroup.index_eq_card]
  induction j with
  | zero => exact le_of_eq (by rw [Subgroup.derivedSeries_zero, Subgroup.index_top, pow_zero])
  | succ j ih =>
    have hle := Subgroup.derivedSeries_antitone G (Nat.le_succ j)
    rw [← Subgroup.relIndex_mul_index hle, pow_succ']
    exact Nat.mul_le_mul (hb _ (Nat.lt_succ_self _))
      (ih fun i hi => hb i (Nat.lt_succ_of_lt hi))

/- Stabilization in the actual group follows from a strict upper bound
on derived length for the truncated solvable quotient. -/
theorem plateau (j : ℕ) {k : ℕ} (hk : k < j)
    (hd : Subgroup.derivedSeries (G ⧸ Subgroup.derivedSeries G j) k = ⊥) :
    Subgroup.derivedSeries G j = Subgroup.derivedSeries G (j+1) := by
  have h : Subgroup.derivedSeries G k ≤ Subgroup.derivedSeries G j := by
    rw [← QuotientGroup.ker_mk' (Subgroup.derivedSeries G j),
       ← Subgroup.map_eq_bot_iff, Subgroup.map_derivedSeries_eq
         (QuotientGroup.mk'_surjective _)]
    exact hd
  apply le_antisymm _ (Subgroup.derivedSeries_antitone G (Nat.le_succ j))
  calc
    _ ≤ Subgroup.derivedSeries G (k+1) := Subgroup.derivedSeries_antitone G hk
    _ ≤ Subgroup.derivedSeries G (j+1) := by
      rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mono h h

theorem trivial_solvable_image [Group H] [Group.IsSolvable H] (f : G →* H)
    {W : Subgroup G} (hw : W = ⁅W, W⁆) : W ≤ f.ker := by
  obtain ⟨k,hk⟩ := Group.IsSolvable.solvable (G := H)
  suffices hi : ∀ i, W.map f ≤ Subgroup.derivedSeries H i by
    exact (Subgroup.map_eq_bot_iff _).mp (le_bot_iff.mp ((hi k).trans hk.le))
  intro i
  induction i with
  | zero => rw [Subgroup.derivedSeries_zero]; exact le_top
  | succ i ih =>
    rw [hw, Subgroup.map_commutator, Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_mono ih ih

end Ten.Volume

