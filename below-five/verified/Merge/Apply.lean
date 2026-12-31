import Merge.Blocks
import Merge.Global

/-!
# Applying the tree to arbitrary nested permutation groups

The geometry comes from W. The smaller group H contains the witnesses
at the leaves and the words formed by merging. Its test allows a
conjugating element of displacement at most R.
-/
open Finset Ten.LocalBreak ShortNormal
open scoped Classical
noncomputable section
namespace WeightedTree

variable {n : ℕ} {α P : Type*} [Fintype α] {M h b D r K : ℕ}
    {d : Ten.Law.Gauge (A n)} {U R : ℝ}

def available (H : Subgroup (A n)) (d : Ten.Law.Gauge (A n)) (R budget : ℝ)
    (X : Set (Fin n)) :=
  ∃ g ∈ H, g ≠ 1 ∧ fixes g X ∧ d.dist g + 2*R ≤ budget

def bill (U : ℝ) (k : ℕ) := U*4^k

theorem bill_le {i j : ℕ} (p : 0 ≤ U) (le : i ≤ j) : bill U i ≤ bill U j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) p

structure Setting (α P : Type*) [Fintype α] (M h b D r K : ℕ)
    (d : Ten.Law.Gauge (A n)) (R U : ℝ) where
  B : α → Set (Fin n)
  W : P → Set (A n)
  H : P → Subgroup (A n)
  level : P → ℕ
  inside : ∀ p, H p ≤ Subgroup.closure (W p)
  invariant : ∀ p, action B (W p)
  reverse : ∀ p, ∀ u ∈ W p, u⁻¹ ∈ W p
  normal : ∀ p, ∀ g ∈ H p, d.dist g ≤ bill U K →
    Subgroup.closure (ShortNormal.orbit (W p) {g}) = stage (W p) {g} h
  seed : ∀ p (Z : Finset α), Z.card ≤ M → available (H p) d R U (letters B Z)
  refinement : ∀ p, level p < 2*D → ∀ Z : Finset α, M < Z.card →
    ∃ q, (W q ⊆ W p ∧ H q ≤ H p) ∧ level q ≤ level p+1 ∧
      ∀ y i, i ≤ (D+1)*((D+1)*h) → disk B (W q) y i ⊆ Z →
        (disk B (W q) y i).card ≤ M ∨ r*(disk B (W q) y i).card ≤ Z.card
  room : Nat.clog 2 (2*b)+D+1 ≤ K
  shrink : 1 ≤ r
  positive : 0 < b
  budget : 0 ≤ U
  price : 0 ≤ R

namespace Setting

variable (A₀ : Setting α P M h b D r K d R U)

def ready (p : P) (Z : Set α) (k : ℕ) :=
  available (A₀.H p) d R (bill U k) (letters A₀.B Z)

def rules (success : ∀ p, test (A₀.H p) d R (bill U K)) : Rules α P M h b D r K where
  level := A₀.level
  comp := fun p => component A₀.B (A₀.W p)
  ball := fun p => disk A₀.B (A₀.W p)
  done := A₀.ready
  refineAt := fun p q => A₀.W q ⊆ A₀.W p ∧ A₀.H q ≤ A₀.H p
  part := fun _ => component_part _ _
  self := fun _ _ _ => disk_self
  sub := fun _ _ _ => disk_sub
  mono := fun _ _ _ _ h => disk_mono h
  nest := fun _ _ sub _ _ _ _ h => disk_nest sub.1 h
  raise := by
    rintro p Z i j le _ ⟨g,hg,ne,f,size⟩
    exact ⟨g,hg,ne,f,size.trans (bill_le A₀.budget le)⟩
  cut := by
    rintro p X Y i sub ⟨g,hg,ne,f,size⟩
    exact ⟨g,hg,ne,fun z hz => f z (letters_mono sub hz),size⟩
  back := by
    rintro p q sub X i ⟨g,hg,ne,f,size⟩
    exact ⟨g,sub.2 hg,ne,f,size⟩
  leaf := by
    intro p Z h
    unfold ready
    rw [bill,pow_zero,mul_one]
    exact A₀.seed p Z h
  merge := by
    intro p X Y i hi sx sy fx fy
    have sa := stable_of_full (A₀.invariant p) (A₀.inside p) sx
    have sb := stable_of_full (A₀.invariant p) (A₀.inside p) sy
    have h := paid.merge (success p) A₀.price (bill_le A₀.budget (Nat.le_of_succ_le hi))
      (X:=letters A₀.B X) (Y:=letters A₀.B Y) ⟨sa,fx⟩ ⟨sb,fy⟩
    unfold ready
    rw [letters_union,bill,pow_succ,← mul_assoc]
    exact h.2
  fill := by
    rintro p x i hi ⟨g,hg,ne,f,size⟩
    have small := size.trans (bill_le A₀.budget hi)
    have closed := A₀.normal p g hg (by linarith only [small,A₀.price])
    exact ⟨g,hg,ne,fill_component (A₀.invariant p) (A₀.reverse p) closed f,size⟩
  split := A₀.refinement
  room := A₀.room
  shrink := A₀.shrink
  positive := A₀.positive

theorem finish (success : ∀ p, test (A₀.H p) d R (bill U K)) (p : P)
    (start : A₀.level p = 0) (large : b ≤ Fintype.card α) (depth : Fintype.card α < r^D) :
    ∃ Z : Finset α, b ≤ Z.card ∧
      available (A₀.H p) d R (bill U K) (letters A₀.B Z) :=
  (A₀.rules success).finish p start large depth

#print axioms finish
end Setting
end WeightedTree
end

