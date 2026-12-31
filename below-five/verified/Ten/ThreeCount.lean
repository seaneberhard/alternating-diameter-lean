import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped Classical
noncomputable section
namespace Ten.Three
variable {X A B T : Type*} {M : ℕ}

def Avoid (p : X → A) (q : X → B) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    p x ≠ p y → q x ≠ q y → p x ≠ p z → q x ≠ q z →
    p y ≠ p z → q y ≠ q z → False

def Short (p : X → A) (S : Finset X) (M : ℕ) : Prop :=
  ∀ u, (S.filter fun x => p x = u).card ≤ M

theorem cover (p : X → A) (q : X → B) (S : Finset X) (h : Avoid p q S)
    (hp : Short p S M) (hq : Short q S M) : S.card ≤ 4 * M := by
  by_cases he : S.Nonempty
  · obtain ⟨x,hx⟩ := he
    let N (x : X) := (S.filter fun y => p y = p x) ∪ (S.filter fun y => q y = q x)
    have hN (t : X) : (N t).card ≤ M + M :=
      (card_union_le _ _).trans (Nat.add_le_add (hp _) (hq _))
    have no (s t : X) (hs : s ∈ S) (ht : s ∉ N t) : p t ≠ p s ∧ q t ≠ q s :=
      ⟨fun e => ht (mem_union.mpr (.inl (mem_filter.mpr ⟨hs,e.symm⟩))),
       fun e => ht (mem_union.mpr (.inr (mem_filter.mpr ⟨hs,e.symm⟩)))⟩
    by_cases hs : S ⊆ N x
    · have he := (card_le_card hs).trans (hN x)
      omega
    obtain ⟨y,hy,hn⟩ := not_subset.mp hs
    have xy := no y x hy hn
    have ha : S ⊆ N x ∪ N y := by
      intro z hz
      by_contra hh
      have xz := no z x hz (fun e => hh (mem_union.mpr (.inl e)))
      have yz := no z y hz (fun e => hh (mem_union.mpr (.inr e)))
      exact h x hx y hy z hz xy.1 xy.2 xz.1 xz.2 yz.1 yz.2
    have ht := ((card_le_card ha).trans (card_union_le _ _)).trans (Nat.add_le_add (hN x) (hN y))
    omega
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _

def LineBound (p : X → A) (q : X → B) (r : X → T)
    (S : Finset X) (M : ℕ) : Prop :=
  ∀ u, ∀ v, M < (S.filter fun x => r x = u ∧ p x = v).card →
    ∀ x ∈ S, ∀ y ∈ S, q x = q y → x = y

theorem mark_count (p : X → A) (q : X → B) (r : X → T)
    (S : Finset X) (m : ℕ) (hm : 1 ≤ M)
    (hp : (S.image p).card ≤ m) (hq : (S.image q).card ≤ m) (hr : (S.image r).card ≤ m)
    (h : ∀ u, Avoid p q (S.filter fun x => r x = u))
    (hpq : LineBound p q r S M) (hqp : LineBound q p r S M) :
    S.card ≤ 4 * M * m := by
  by_cases h0 : S.card ≤ m
  · exact h0.trans (Nat.le_mul_of_pos_left _ (by omega))
  let f u := S.filter fun x => r x = u
  have hh : ∀ u, (f u).card ≤ 4 * M := by
    intro u
    apply cover p q (f u) (h u)
    · intro v
      rw [show f u = S.filter (fun x => r x = u) from rfl, filter_filter]
      by_contra! hx
      have he : Set.InjOn q (↑S) := fun x ha y hb e => hpq u v hx x ha y hb e
      rw [card_image_of_injOn he] at hq
      contradiction
    · intro v
      rw [show f u = S.filter (fun x => r x = u) from rfl, filter_filter]
      by_contra! hx
      have he : Set.InjOn p (↑S) := fun x ha y hb e => hqp u v hx x ha y hb e
      rw [card_image_of_injOn he] at hp
      contradiction
  have hs : S ⊆ (S.image r).biUnion f := by
    intro x hx
    exact mem_biUnion.mpr ⟨r x, mem_image_of_mem _ hx, mem_filter.mpr ⟨hx,rfl⟩⟩
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ ∑ u ∈ S.image r, (f u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ S.image r, 4 * M := sum_le_sum (fun u _ => hh u)
    _ = 4 * M * (S.image r).card := by rw [sum_const, Nat.mul_comm (4 * M)]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hr

#print axioms mark_count
end Ten.Three
