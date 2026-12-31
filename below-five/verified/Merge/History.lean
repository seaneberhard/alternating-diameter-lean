import Structure.Pair

/-!
# The first failed commutation test

A predecessor may be the last completed batch of pins. We only ask for
a strictly decreasing rank, containment of the generated groups and the
inclusion of short words fixing the new points. The test bounds do not
need to change between batches.
-/
open Finset Real Ten.LocalBreak ShortNormal Ten.Passage.Chain.Residual
open scoped Classical
noncomputable section
namespace WeightedTree

variable {n : ℕ} {S T : Set (A n)} {d : Ten.Law.Gauge (A n)} {Q : Type*}
    {small middle large : ℝ}

def permitted (d : Ten.Law.Gauge (A n)) (small middle large : ℝ) (x y : A n) :=
  (d.dist x ≤ middle ∧ d.dist y ≤ middle) ∨ (d.dist x ≤ small ∧ d.dist y ≤ large)

def good (S : Set (A n)) (d : Ten.Law.Gauge (A n)) (small middle large : ℝ) :=
  ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x ≠ 1 → y ≠ 1 →
    permitted d small middle large x y → Break S x y

structure Chain (Q : Type*) (d : Ten.Law.Gauge (A n)) (small : ℝ) where
  alphabet : Q → Set (A n)
  rank : Q → ℕ
  symmetric : ∀ p, ∀ x ∈ alphabet p, x⁻¹ ∈ alphabet p
  cost : ∀ p, ∀ x ∈ alphabet p, d.dist x ≤ (n:ℝ)^(1.055:ℝ)
  diff : ∀ p, ∀ u ∈ alphabet p, ∀ v ∈ alphabet p, d.dist (u⁻¹*v) ≤ small
  previous : ∀ q, Subgroup.closure (alphabet q) = ⊤ ∨
    ∃ p, rank p < rank q ∧ Subgroup.closure (alphabet q) ≤ Subgroup.closure (alphabet p) ∧
      num n 3.998 ≤ (Fintype.card (alphabet p):ℝ) ∧
      ∃ k : ℕ, (k:ℝ) ≤ log (n:ℝ)^(1.9964:ℝ) ∧
      ∃ P : Fin k → Fin n, fibre (alphabet p) (2*(1+reach n)) P ⊆ alphabet q

structure Failure (S : Set (A n)) (d : Ten.Law.Gauge (A n)) (small middle large : ℝ)
    (a b : A n) : Prop where
  memA : a ∈ Subgroup.closure S
  memB : b ∈ Subgroup.closure S
  nonA : a ≠ 1
  nonB : b ≠ 1
  short : permitted d small middle large a b
  orbits : Pair S a b
  many : ∀ c ∈ Subgroup.closure S, c ≠ 1 → d.dist c ≤ large →
    num n 2.9965 < ((values S (signal c)).card:ℝ)

theorem simpleGood (hn : 5 ≤ n) (gen : Subgroup.closure S = ⊤) :
    good S d small middle large := by
  intro x _ y _ nx ny _
  obtain ⟨g,ne⟩ := exists_break hn nx ny
  exact ⟨g,by rw [gen];trivial,ne⟩

theorem Chain.first (C : Chain Q d small) (hn : 5 ≤ n)
    (lo : small ≤ middle) (hi : middle ≤ large) (cap : large ≤ (n:ℝ)^(1.092:ℝ))
    (orbit : AtFailure d) (supply : Abundant d)
    (start : Q) (bad : ¬good (C.alphabet start) d small middle large) :
    ∃ q a b, Failure (C.alphabet q) d small middle large a b := by
  have e : ∃ m : ℕ, ∃ q, C.rank q = m ∧ ¬good (C.alphabet q) d small middle large :=
    ⟨_,start,rfl,bad⟩
  obtain ⟨q,rq,fail⟩ := Nat.find_spec e
  obtain ⟨p,less,le,big,k,pk,P,diff⟩ := (C.previous q).resolve_left
    (fun gen => fail (simpleGood hn gen))
  have was : good (C.alphabet p) d small middle large := by
    by_contra no
    exact Nat.find_min e (less.trans_eq rq) ⟨p,rfl,no⟩
  have detect (c : A n) (hc : c ∈ Subgroup.closure (C.alphabet q))
      (ne : c ≠ 1) (cheap : d.dist c ≤ large) : detects (C.alphabet p) c := by
    intro u hu v hv nd
    exact was (u⁻¹*v) (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure hu))
      (Subgroup.subset_closure hv)) c (le hc) (fun h => nd (inv_mul_eq_one.mp h))
      ne (Or.inr ⟨C.diff p u hu v hv,cheap⟩)
  unfold good at fail
  push Not at fail
  obtain ⟨a,ha,b,hb,na,nb,t,no⟩ := fail
  have size : d.dist a ≤ large ∧ d.dist b ≤ large := by
    rcases t with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨x.trans hi,y.trans hi⟩
    · exact ⟨x.trans (lo.trans hi),y⟩
  have atStep := orbit _ _ (C.symmetric p) (C.cost p) (C.cost q) big k pk P diff
  have many := supply _ (C.symmetric p) (C.cost p) big k pk P _ diff
  exact ⟨q,a,b,ha,hb,na,nb,t,
    atStep _ _ (size.1.trans cap) (size.2.trans cap)
      (detect _ ha na size.1) (detect _ hb nb size.2) no,
    fun c hc ne cheap => many c (cheap.trans cap) (detect c hc ne cheap)⟩

#print axioms Chain.first
end WeightedTree
end

