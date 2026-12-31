import Merge.Cover

/-!
# Refinement rules for the tree of commutators

A node represents a list of pins. There are two different objects at a
node. Components and balls describe the geometry. The predicate done
asserts the existence of a nonidentity word at a stated height, fixing the
target pointwise. The allowed words can form a smaller group than the one
used for the geometry.
-/

open Finset
open scoped Classical
namespace WeightedTree

def full {α : Type*} (C : α → Finset α) (Z : Set α) :=
  ∀ x ∈ Z, (C x:Set α) ⊆ Z

theorem full.union {α : Type*} {C : α → Finset α} {Z T : Set α}
    (a : full C Z) (b : full C T) : full C (Z ∪ T) := by
  intro x hx y hy
  exact hx.elim (fun h => Or.inl (a _ h hy)) (fun h => Or.inr (b _ h hy))

theorem partition.full {α : Type*} {C : α → Finset α} (p : partition C) (x : α) :
    WeightedTree.full C (C x:Set α) := by
  intro z hz
  rw [p.2 x z hz]

structure Rules (α P : Type*) (M h b D r K : ℕ) where
  level : P → ℕ
  comp : P → α → Finset α
  ball : P → α → ℕ → Finset α
  done : P → Set α → ℕ → Prop
  refineAt : P → P → Prop
  part : ∀ p, partition (comp p)
  self : ∀ p x i, x ∈ ball p x i
  sub : ∀ p x i, ball p x i ⊆ comp p x
  mono : ∀ p x i j, i ≤ j → ball p x i ⊆ ball p x j
  nest : ∀ p q, refineAt p q → ∀ x y i j, y ∈ ball p x i → ball q y j ⊆ ball p x (i+j)
  raise : ∀ p Z i j, i ≤ j → j ≤ K → done p Z i → done p Z j
  cut : ∀ p X Y i, X ⊆ Y → done p Y i → done p X i
  back : ∀ p q, refineAt p q → ∀ Z i, done q Z i → done p Z i
  leaf : ∀ p (Z : Finset α), Z.card ≤ M → done p Z 0
  merge : ∀ p X Y i, i+1 ≤ K → full (comp p) X → full (comp p) Y →
    done p X i → done p Y i → done p (X ∪ Y) (i+1)
  fill : ∀ p x i, i ≤ K → done p (ball p x h) i → done p (comp p x) i
  split : ∀ p, level p < 2*D → ∀ Z : Finset α, M < Z.card →
    ∃ q, refineAt p q ∧ level q ≤ level p+1 ∧
      ∀ y i, i ≤ (D+1)*((D+1)*h) → ball q y i ⊆ Z →
        (ball q y i).card ≤ M ∨ r*(ball q y i).card ≤ Z.card
  room : Nat.clog 2 (2*b)+D+1 ≤ K
  shrink : 1 ≤ r
  positive : 0 < b

namespace Rules
variable {α P : Type*} {M h b D r K d : ℕ} (A : Rules α P M h b D r K)

theorem assemble {p : P} {s : ℕ} {I : Finset α} {w : α → ℕ} (ne : I.Nonempty)
    (cost : Nat.clog 2 s+d+1 ≤ K)
    (pos : ∀ i ∈ I, 0 < w i) (total : ∑ i ∈ I, w i ≤ s)
    (ready : ∀ i ∈ I, A.done p (A.comp p i) (Nat.clog 2 (w i)+d)) :
    A.done p (I.biUnion (A.comp p)) (Nat.clog 2 s+d+1) := by
  let F := fun Z i => full (A.comp p) Z ∧ A.done p Z i
  have up : ∀ Z i j, i ≤ j → j ≤ K → F Z i → F Z j :=
    fun Z i j l t a => ⟨a.1,A.raise p Z i j l t a.2⟩
  have join : ∀ X Y i, i+1 ≤ K → F X i → F Y i → F (X ∪ Y) (i+1) := by
    intro X Y i hi u v
    exact ⟨u.1.union v.1,A.merge p X Y i hi u.1 v.1 u.2 v.2⟩
  have step := combine (Z:=fun x => (A.comp p x:Set α)) F up join cost ne pos total
    (fun i hi => ⟨(A.part p).full i,ready i hi⟩)
  have eq : (I.biUnion (A.comp p) : Set α) =
      enclose I (fun x => (A.comp p x:Set α)) := by
    ext
    exact mem_biUnion
  rw [eq]
  exact step.2

include A in
theorem fits {s : ℕ} (le : s ≤ b) (dt : d ≤ D) : Nat.clog 2 s+d ≤ K := by
  have e := Nat.clog_mono_right 2 (show s ≤ 2*b by omega)
  have c := A.room
  omega

theorem below {i : ℕ} (le : i ≤ D) : i*h ≤ (D+1)*((D+1)*h) := by
  have a : i ≤ (D+1)*(D+1) := by nlinarith
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right h a

end Rules

theorem descend {r d x y M : ℕ} (small : x < r^(d+1))
    (child : y ≤ M ∨ r*y ≤ x) : y ≤ M ∨ y < r^d := by
  apply child.imp_right
  intro cost
  rw [pow_succ'] at small
  have h : r*y < r*r^d := cost.trans_lt small
  exact Nat.lt_of_mul_lt_mul_left h

#print axioms Rules.assemble
end WeightedTree

