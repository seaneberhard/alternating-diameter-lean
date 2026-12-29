import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Ring

/-!
# Avoiding a fixed graph with independent signs

In the proof of Lemma 5.4 condition on the old graph, the permutations and
all past signs. Keep track of the letter before a block and the next colour.
A continuation may be rejected at the centre. Here we count sign strings
that avoid all such rejections. We do not condition on future exposures.
-/
open Finset
open scoped Classical
noncomputable section

namespace Ten.Escape

variable {X : Type*}

structure Trial (X : Type*) where
  go : X → Bool → X
  ok : X → Bool → Prop

/-- Number of accepted strings of n signs, weighted at their final point. -/
def count (T : Trial X) (f : X → ℕ) : ℕ → X → ℕ
  | 0, x => f x
  | n+1, x =>
    (if T.ok x false then count T f n (T.go x false) else 0) +
    (if T.ok x true then count T f n (T.go x true) else 0)

def allGood (T : Trial X) (j : ℕ) (x : X) := count T (fun _ => 1) j x = 2 ^ j

variable (T : Trial X)

theorem upper (f : X → ℕ) (n : ℕ) {M : ℕ} (h : ∀ x, f x ≤ M) (x : X) :
    count T f n x ≤ count T (fun _ => 1) n x * M := by
  induction n generalizing x with
  | zero => simpa only [count, one_mul] using h x
  | succ n ih =>
    simp only [count, add_mul]
    apply Nat.add_le_add <;> split <;> simp [ih]

theorem total (n : ℕ) (x : X) : count T (fun _ => 1) n x ≤ 2 ^ n := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih =>
    rw [count, pow_succ]
    have a := ih (T.go x false)
    have b := ih (T.go x true)
    split <;> split <;> omega

theorem tail {n : ℕ} {x : X} (h : allGood T (n+1) x) (b : Bool) :
    T.ok x b ∧ allGood T n (T.go x b) := by
  have a := total T n (T.go x false)
  have c := total T n (T.go x true)
  have p : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
  unfold allGood at *
  rw [count, pow_succ] at h
  split at h <;> split at h <;> cases b <;> first | exact ⟨by assumption,by omega⟩ | omega

theorem shorten {n : ℕ} {x : X} (h : allGood T (n+1) x) : allGood T n x := by
  induction n generalizing x with
  | zero => simp [allGood, count]
  | succ n ih =>
    obtain ⟨hf, af⟩ := tail T h false
    obtain ⟨ht, at'⟩ := tail T h true
    have a := ih af
    have b := ih at'
    unfold allGood at a b ⊢
    rw [count, ite_eq_left hf, ite_eq_left ht, a, b, pow_succ]
    omega

theorem split_count (f : X → ℕ) (n m : ℕ) (x : X) :
    count T f (n+m) x = count T (count T f m) n x := by
  induction n generalizing x with
  | zero => simp [count]
  | succ n ih => simp only [Nat.succ_add, count, ih]

variable {K : ℕ} (B : Finset X)
    (both : ∀ x, T.ok x false → T.ok x true → x ∈ B)
    (small : B.card ≤ K)
    (escape : ∀ S : Finset X, S ⊆ B → (∀ x ∈ S, ∀ b, T.go x b ∈ S) → S = ∅)

def survivors (j : ℕ) := B.filter (allGood T (j+1))

include both small escape in
theorem erode (j : ℕ) :
    (survivors T B j).card + j ≤ K ∨ survivors T B j = ∅ := by
  induction j with
  | zero =>
    exact Or.inl ((card_le_card (filter_subset _ B)).trans small)
  | succ j ih =>
    have sub : survivors T B (j+1) ⊆ survivors T B j := by
      intro x h
      obtain ⟨hx,H⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hx,shorten T H⟩
    by_cases eq : survivors T B (j+1) = survivors T B j
    · right
      apply escape _ (filter_subset _ B)
      intro x hx b
      have hp := (tail T (mem_filter.mp hx).2 b).2
      change T.go x b ∈ survivors T B (j+1)
      rw [eq]
      exact mem_filter.mpr ⟨both _ (tail T hp false).1 (tail T hp true).1,hp⟩
    · have lt := card_lt_card (show survivors T B (j+1) ⊂ survivors T B j from
        ⟨sub, fun a => eq (Subset.antisymm sub a)⟩)
      rcases ih with ih|ih
      · left; omega
      · rw [ih,card_empty] at lt
        omega

include both small escape in
theorem one_block (x : X) : count T (fun _ => 1) (K+1) x ≤ 2^(K+1)-1 := by
  have p := total T (K+1) x
  by_contra! q
  have h : allGood T (K+1) x := by unfold allGood; omega
  have mem : x ∈ survivors T B K :=
    mem_filter.mpr ⟨both _ (tail T h false).1 (tail T h true).1, h⟩
  have l := card_pos.mpr (show (survivors T B K).Nonempty from ⟨x,mem⟩)
  rcases erode T B both small escape K with a|a
  · omega
  · rw [a,card_empty] at l
    omega

include both small escape in
/-- Divide by the total count 2^((K+1)*r) to obtain the exponential tail. -/
theorem blocks (r : ℕ) (x : X) :
    count T (fun _ => 1) ((K+1)*r) x ≤ (2^(K+1)-1)^r := by
  induction r generalizing x with
  | zero => simp [count]
  | succ r ih =>
    rw [Nat.mul_succ, Nat.add_comm ((K+1)*r), split_count, pow_succ']
    exact (upper T _ _ ih x).trans (Nat.mul_le_mul_right _ (one_block T B both small escape x))

end Ten.Escape
end
#print axioms Ten.Escape.one_block
#print axioms Ten.Escape.blocks
