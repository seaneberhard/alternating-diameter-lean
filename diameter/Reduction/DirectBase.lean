import Reduction.OverlapDouble

/-! A finite comparison for the joint prefix tests in the reading version.
The weight a is signed. A test A asks only for all matches in A.
No independence of the match events, or positivity of the weights, is assumed. -/
open Finset
noncomputable section
namespace Babai.Alt.Prefix
variable {I Ω : Type} [DecidableEq I] [Fintype Ω]

/-- Knowing all the containment sums controls every bounded function of
the match set. The cost is at most three per position. -/
theorem kernel (P : Finset I) (S : Ω → Finset I) (a : Ω → ℝ)
    (K : Finset I → ℝ) (M ε : ℝ)
    (bounded : ∀ A ⊆ P, |K A| ≤ M)
    (tests : ∀ A ⊆ P, |∑ x, if A ⊆ S x then a x else 0| ≤ ε) :
    |∑ x, a x * K (S x ∩ P)| ≤ 3 ^ P.card * M * ε := by
  induction P using Finset.induction_on generalizing a K M with
  | empty =>
    have ht := tests ∅ (by simp)
    simp only [empty_subset, ↓reduceIte] at ht
    have hb := bounded ∅ (by simp)
    simp only [inter_empty, ← sum_mul, abs_mul, card_empty, pow_zero, one_mul]
    rw [mul_comm M]
    exact mul_le_mul ht hb (abs_nonneg _) ((abs_nonneg _).trans ht)
  | @insert i P hi ih =>
    let d : Finset I → ℝ := fun A => K (insert i A) - K A
    let a' : Ω → ℝ := fun x => if i ∈ S x then a x else 0
    have psub : P ⊆ insert i P := subset_insert _ _
    have small := ih a K M (fun A h => bounded A (h.trans psub))
      (fun A h => tests A (h.trans psub))
    have bd : ∀ A ⊆ P, |d A| ≤ 2*M := by
      intro A h
      exact (abs_sub _ _).trans ((add_le_add (bounded _ (insert_subset_insert i h))
        (bounded _ (h.trans psub))).trans_eq (two_mul M).symm)
    have tst : ∀ A ⊆ P, |∑ x, if A ⊆ S x then a' x else 0| ≤ ε := by
      intro A h
      have eq : (∑ x, if A ⊆ S x then a' x else 0) =
          ∑ x, if insert i A ⊆ S x then a x else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases e : i ∈ S x <;> simp [a', insert_subset_iff, e]
      rw [eq]
      exact tests _ (insert_subset_insert i h)
    have big := ih a' d (2*M) bd tst
    have split : (∑ x, a x * K (S x ∩ insert i P)) =
        (∑ x, a x * K (S x ∩ P)) + ∑ x, a' x * d (S x ∩ P) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      by_cases e : i ∈ S x
      · have eq : S x ∩ insert i P = insert i (S x ∩ P) := by
          ext j
          by_cases h : j = i <;> simp [h,e]
        rw [eq]
        simp only [a', e, ↓reduceIte, d]
        ring
      · have eq : S x ∩ insert i P = S x ∩ P := by
          ext j
          by_cases h : j = i <;> simp [h,e]
        simp [eq, a', e]
    rw [split, card_insert_of_notMem hi, pow_succ]
    exact (abs_add_le _ _).trans ((add_le_add small big).trans_eq (by ring))

/-- Only low order signed tests and the absolute mass at the cutoff are
needed. In the application a is the signed law times a fourth power,
and S x records the positions at which two inverse prefixes meet. -/
theorem cutoff (P : Finset I) (S : Ω → Finset I) (a : Ω → ℝ)
    (K : Finset I → ℝ) (M ε r : ℝ) (b : ℕ)
    (support : ∀ x, S x ⊆ P) (bounded : ∀ A ⊆ P, |K A| ≤ M)
    (low : ∀ A ⊆ P, A.card ≤ b → |∑ x, if A ⊆ S x then a x else 0| ≤ ε)
    (tail : ∀ A ⊆ P, A.card = b → (∑ x, if A ⊆ S x then |a x| else 0) ≤ r) :
    |∑ x, a x * K (S x)| ≤ 3 ^ P.card * M * max ε r := by
  have tests : ∀ A ⊆ P, |∑ x, if A ⊆ S x then a x else 0| ≤ max ε r := by
    intro A h
    rcases le_or_gt A.card b with small | large
    · exact (low A h small).trans (le_max_left _ _)
    obtain ⟨D, hd, eq⟩ := exists_subset_card_eq large.le
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      ((tail D (hd.trans h) eq).trans (le_max_right _ _)))
    apply sum_le_sum
    intro x _
    by_cases hx : A ⊆ S x
    · simp [hx, hd.trans hx]
    · by_cases hdx : D ⊆ S x <;> simp [hx, hdx]
  have result := kernel P S a K M (max ε r) bounded tests
  simpa only [fun x => inter_eq_left.mpr (support x)] using result

variable {R Z : Type} [Fintype R] [Fintype Z]

/-- Expand a squared comparison before estimating it. U can be an
arbitrary array, in particular a vector of fourth products. -/
theorem expand (p : R → ℝ) (L : R → Ω → ℝ) (ξ : Ω → ℝ) (U : Ω → Z → ℝ) :
    (∑ r, p r * ∑ z, (∑ v, ξ v * L r v * U v z)^2) =
      ∑ w, ξ w * ∑ v, (ξ v * ∑ z, U v z * U w z) * ∑ r, p r * L r v * L r w := by
  simp only [sq, mul_sum, sum_mul]
  conv_lhs =>
    arg 2; ext r
    rw [sum_comm]
    arg 2; ext w
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro z _
  ring

/-- The signed tests and one absolute tail bound give a mean square
comparison. The two-copy kernel here is exact (uniform auxiliaries). -/
theorem compare (P : Finset I) (S : Ω → Ω → Finset I)
    (p : R → ℝ) (L : R → Ω → ℝ) (ξ : Ω → ℝ) (U : Ω → Z → ℝ)
    (K : Ω → Finset I → ℝ) (M ε r : ℝ) (b : ℕ)
    (support : ∀ w v, S w v ⊆ P)
    (pair : ∀ w v, (∑ t, p t * L t v * L t w) = K w (S w v))
    (bounded : ∀ w A, A ⊆ P → |K w A| ≤ M)
    (low : ∀ w A, A ⊆ P → A.card ≤ b →
      |∑ v, if A ⊆ S w v then ξ v * ∑ z, U v z * U w z else 0| ≤ ε)
    (tail : ∀ w A, A ⊆ P → A.card = b →
      (∑ v, if A ⊆ S w v then |ξ v * ∑ z, U v z * U w z| else 0) ≤ r) :
    (∑ t, p t * ∑ z, (∑ v, ξ v * L t v * U v z)^2) ≤
        (∑ w, |ξ w|) * (3 ^ P.card * M * max ε r) := by
  rw [expand, sum_mul]
  apply sum_le_sum
  intro w _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simp_rw [pair w]
  exact cutoff P (S w) (fun v => ξ v * ∑ z, U v z * U w z)
    (K w) M ε r b (support w) (bounded w) (low w) (tail w)


end Babai.Alt.Prefix
end

open Finset Real
noncomputable section
namespace Babai.Alt.Direct
open Classical
variable {n p q : ℕ} {G : Type} {B C : Finset G}
def diff (μ : Law B) (ν : Law C) (x : G) : ℝ := μ.weight x - ν.weight x
def meets (P : Tuples n p) (D : Fin p → Finset (Fin n)) (v : A n) : Finset (Fin p) :=
  univ.filter fun i => (v⁻¹ • P) i ∈ D i
def idx (I : Finset (Fin p)) : Fin I.card ↪ Fin p :=
  I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
abbrev Vec (n q : ℕ) := (Tuples n q × Tuples n q) × (Tuples n q × Tuples n q)
def vec (u : Tuples n q → ℝ) (v : A n) :=
  squareVec (squareVec (Overlap.moved u v))
def dot4 (u : Tuples n q → ℝ) (v w : A n) :=
  pairing (vec u v) (vec u w)
def delta {B C : Finset (A n)} (μ : Law B) (ν : Law C)
    (E : A n → Prop) (u : Tuples n q → ℝ) :=
  fun z => ∑ v, diff μ ν v * bit (E v) * vec u v z
end Babai.Alt.Direct
end
