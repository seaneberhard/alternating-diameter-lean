import Families.Merge

/-!
# Keeping whole families throughout the weighted tree
-/
open Finset Ten.LocalBreak ShortNormal WeightedTree
open scoped Classical
noncomputable section
namespace Families

variable {n : ℕ} {α P : Type*} [Fintype α] {M h b D r K : ℕ}
    {d : Ten.Law.Gauge (A n)} {U R : ℝ}

structure Scheme (α P : Type*) [Fintype α] (M h b D r K : ℕ)
    (d : Ten.Law.Gauge (A n)) (R U : ℝ) where
  B : α → Set (Fin n)
  W : P → Set (A n)
  H : Subgroup (A n)
  level : P → ℕ
  inside : ∀ p, W p ⊆ H
  cheap : ∀ p, ∀ z ∈ W p, d.dist z ≤ R
  plenty : ∀ p, num n 3.998 ≤ (Fintype.card (W p):ℝ)
  ceiling : R ≤ bill U K
  safe : Safe d (4*bill U K)
  exclude : Exclusion H d (4*bill U K)
  supply : Threshold n
  invariant : ∀ p, action B (W p)
  reverse : ∀ p, ∀ u ∈ W p, u⁻¹ ∈ W p
  normal : ∀ p, ∀ g ∈ Subgroup.closure (W p), d.dist g ≤ bill U K →
    Subgroup.closure (ShortNormal.orbit (W p) {g}) = stage (W p) {g} h
  seed : ∀ p (Z : Finset α), Z.card ≤ M → Done (Subgroup.closure (W p)) d R U (letters B Z)
  refinement : ∀ p, level p < 2*D → ∀ Z : Finset α, M < Z.card →
    ∃ q, W q ⊆ W p ∧ level q ≤ level p+1 ∧
      ∀ y i, i ≤ (D+1)*((D+1)*h) → disk B (W q) y i ⊆ Z →
        (disk B (W q) y i).card ≤ M ∨ r*(disk B (W q) y i).card ≤ Z.card
  room : Nat.clog 2 (2*b)+D+1 ≤ K
  shrink : 1 ≤ r
  positive : 0 < b
  budget : 0 ≤ U
  price : 0 ≤ R

namespace Scheme
variable (S : Scheme α P M h b D r K d R U)

def ready (p : P) (Z : Set α) (k : ℕ) :=
  Done (Subgroup.closure (S.W p)) d R (bill U k) (letters S.B Z)

theorem combine (p : P) {X Y : Set α} {i : ℕ} (hi : i+1 ≤ K)
    (sx : full (component S.B (S.W p)) X) (sy : full (component S.B (S.W p)) Y)
    (x : S.ready p X i) (y : S.ready p Y i) : S.ready p (X ∪ Y) (i+1) := by
  have left := stable_of_full (S.invariant p) le_rfl sx
  have right := stable_of_full (S.invariant p) le_rfl sy
  let W := (S.W p).toFinset
  have large : num n 3.998 ≤ (W.card:ℝ) := by
    simpa only [W,Set.toFinset_card] using S.plenty p
  have cheap : Cheap (Subgroup.closure (S.W p)) d R W :=
    ⟨fun _ h => Subgroup.subset_closure (Set.mem_toFinset.mp h),
      fun _ h => S.cheap p _ (Set.mem_toFinset.mp h)⟩
  have sub := (Subgroup.closure_le _).mpr (S.inside p)
  unfold ready
  rw [letters_union,bill,pow_succ,←mul_assoc]
  exact Families.merge S.supply S.safe S.exclude S.price S.ceiling
    (bill_le S.budget (Nat.le_of_succ_le hi)) sub large cheap left right x y

theorem fill (p : P) (x : α) {i : ℕ} (hi : i ≤ K)
    (ok : S.ready p (disk S.B (S.W p) x h) i) : S.ready p (component S.B (S.W p) x) i := by
  obtain ⟨T,big,good⟩ := ok
  refine ⟨T,big,?_⟩
  intro g hg
  obtain ⟨mem,fix,size⟩ := good _ hg
  have small := size.trans (bill_le S.budget hi)
  have closed := S.normal p g mem (by linarith only [small,S.price])
  exact ⟨mem,fill_component (S.invariant p) (S.reverse p) closed fix,size⟩

#print axioms combine
#print axioms fill
end Scheme
end Families
end
