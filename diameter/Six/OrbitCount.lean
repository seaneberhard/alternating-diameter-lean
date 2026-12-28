import Six.OrbitLists
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Embedding
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous occurrence of short odd paths

The second factorial moment argument for the two involutions
(`paper.tex`, lines 608–615). We use a finite law whose mass at a conjugator
`v` is `p v`. The conclusion keeps the conjugator in the support of the law.
-/

noncomputable section
open Finset Classical

namespace Six.OrbitCount

variable {V : Type*} [Fintype V]

/-- The probability that the count vanishes is at most the relative variance. -/
theorem missing_le (p : V → ℝ) (X : V → ℕ) (μ δ : ℝ)
    (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hμ : 0 < μ) (hmean : ∑ v, p v * (X v : ℝ) = μ)
    (hfact : ∑ v, p v * ((X v : ℝ) * ((X v : ℝ) - 1)) ≤ (1 + δ) * μ ^ 2) :
    (∑ v, if X v = 0 then p v else 0) ≤ 1 / μ + δ := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hμ)
  calc
    _ ≤ ∑ v, p v * ((X v : ℝ) - μ) ^ 2 := by
      rw [sum_mul]
      refine sum_le_sum fun v _ => ?_
      by_cases hv : X v = 0
      · simp [hv]
      · rw [ite_eq_right hv, zero_mul]
        exact mul_nonneg (hp v) (sq_nonneg _)
    _ = (∑ v, p v * ((X v : ℝ) * ((X v : ℝ) - 1))) +
          (∑ v, p v * (X v : ℝ)) * (1 - 2 * μ) + (∑ v, p v) * μ ^ 2 := by
      rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    _ ≤ (1 + δ) * μ ^ 2 + μ * (1 - 2 * μ) + μ ^ 2 := by
      rw [hmean, ht, one_mul]
      exact add_le_add_left (add_le_add_left hfact _) _
    _ = _ := by field_simp; ring

/-- One draw from the original law works for all lengths in `J`.
The counts need not be independent. -/
theorem exists_all_positive_on (Good : V → Prop) (J : Finset ℕ) (p : V → ℝ) (X : ℕ → V → ℕ)
    (μ δ : ℕ → ℝ) (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hμ : ∀ j ∈ J, 0 < μ j)
    (hmean : ∀ j ∈ J, ∑ v, p v * (X j v : ℝ) = μ j)
    (hfact : ∀ j ∈ J, ∑ v, p v * ((X j v : ℝ) * ((X j v : ℝ) - 1)) ≤
      (1 + δ j) * μ j ^ 2)
    (hsmall : ∑ j ∈ J, (1 / μ j + δ j) < ∑ v, if Good v then p v else 0) :
    ∃ v, 0 < p v ∧ Good v ∧ ∀ j ∈ J, 0 < X j v := by
  by_contra h
  have hnn (v : V) (j : ℕ) (_ : j ∈ J) :
      0 ≤ if X j v = 0 then p v else 0 := by
    split
    · exact hp v
    · exact le_rfl
  have cover (v : V) : (if Good v then p v else 0) ≤ ∑ j ∈ J, if X j v = 0 then p v else 0 := by
    by_cases hg : Good v
    case neg => rw [ite_eq_right hg]; exact sum_nonneg (hnn v)
    rw [ite_eq_left hg]
    by_cases hv : 0 < p v
    · have H : ∃ j ∈ J, X j v = 0 := by
        by_contra H'
        exact h ⟨v, hv, hg, fun j hj => Nat.pos_of_ne_zero (fun h0 => H' ⟨j,hj,h0⟩)⟩
      obtain ⟨j, hj, h0⟩ := H
      simpa only [h0, ite_true] using single_le_sum (hnn v) hj
    · exact (le_of_not_gt hv).trans (sum_nonneg (hnn v))
  apply hsmall.not_ge
  calc
    (∑ v, if Good v then p v else 0) ≤ ∑ v, ∑ j ∈ J, if X j v = 0 then p v else 0 := sum_le_sum fun v _ => cover v
    _ = ∑ j ∈ J, ∑ v, if X j v = 0 then p v else 0 := sum_comm
    _ ≤ _ := sum_le_sum fun j hj =>
      missing_le p (X j) (μ j) (δ j) hp ht (hμ j hj) (hmean j hj) (hfact j hj)

theorem exists_all_positive (J : Finset ℕ) (p : V → ℝ) (X : ℕ → V → ℕ)
    (μ δ : ℕ → ℝ) (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hμ : ∀ j ∈ J, 0 < μ j)
    (hmean : ∀ j ∈ J, ∑ v, p v * (X j v : ℝ) = μ j)
    (hfact : ∀ j ∈ J, ∑ v, p v * ((X j v : ℝ) * ((X j v : ℝ) - 1)) ≤
      (1 + δ j) * μ j ^ 2)
    (hsmall : ∑ j ∈ J, (1 / μ j + δ j) < 1) :
    ∃ v, 0 < p v ∧ ∀ j ∈ J, 0 < X j v := by
  obtain ⟨v,hv,_,hall⟩ := exists_all_positive_on (fun _ => True) J p X μ δ hp ht hμ hmean hfact
    (by simpa [ht] using hsmall)
  exact ⟨v,hv,hall⟩

section Assignments

variable {A : Type*}

/-- Mass of an event in a finite weighted sample. -/
def event (p : V → ℝ) (P : V → Prop) : ℝ :=
  ∑ v, if P v then p v else 0

/-- Number of assignments realised by a particular conjugator. -/
def count (S : Finset A) (R : A → V → Prop) (v : V) : ℕ :=
  (S.filter fun a => R a v).card

theorem mean_count (p : V → ℝ) (S : Finset A) (R : A → V → Prop) :
    ∑ v, p v * (count S R v : ℝ) = ∑ a ∈ S, event p (R a) := by
  unfold event
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

omit [Fintype V] in
private theorem ordered_pairs (S : Finset A) (R : A → V → Prop) (v : V) (c : ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, if a ≠ b ∧ R a v ∧ R b v then c else 0) =
      c * ((count S R v : ℝ) * ((count S R v : ℝ) - 1)) := by
  calc
    _ = ∑ a ∈ S, if R a v then (count S R v : ℝ) * c - c else 0 := by
      refine sum_congr rfl fun a ha => ?_
      by_cases hra : R a v
      · rw [ite_eq_left hra]
        calc
          _ = ∑ b ∈ S, ((if R b v then c else 0) - (if a = b then c else 0)) := by
            refine sum_congr rfl fun b _ => ?_
            by_cases hab : a = b
            · subst b
              simp [hra]
            · simp [hab, hra]
          _ = _ := by
            rw [sum_sub_distrib, sum_ite_eq, ite_eq_left ha, ← sum_filter,
              sum_const, nsmul_eq_mul]
            rfl
      · simp [hra]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      unfold count
      ring

/-- The second factorial moment counts ordered pairs of distinct assignments. -/
theorem factorial_count (p : V → ℝ) (S : Finset A) (R : A → V → Prop) :
    (∑ v, p v * ((count S R v : ℝ) * ((count S R v : ℝ) - 1))) =
      ∑ a ∈ S, ∑ b ∈ S, event p (fun v => a ≠ b ∧ R a v ∧ R b v) := by
  unfold event
  simp_rw [← ordered_pairs S R]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun v _ => ?_
  by_cases h : a ≠ b ∧ R a v ∧ R b v <;> simp only [h, ite_false]

theorem factorial_count_le (p : V → ℝ) (S : Finset A) (R : A → V → Prop)
    {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → event p (fun v => R a v ∧ R b v) ≤ u) :
    ∑ v, p v * ((count S R v : ℝ) * ((count S R v : ℝ) - 1)) ≤ (S.card : ℝ) ^ 2 * u := by
  rw [factorial_count]
  calc
    _ ≤ ∑ _a ∈ S, ∑ _b ∈ S, u := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      by_cases hab : a = b
      · subst b
        simpa [event] using hu
      · simpa [hab] using h a ha b hb hab
    _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

end Assignments

/-- For each length, enumerate candidate ordered assignments of a path and
its preimage. The inputs bound single and simultaneous assignment probabilities.
The ratio `hi / lo²` accounts for the two factorial denominators and errors
in the tuple law. No estimates on the moments themselves are required. -/
theorem exists_assignments_on (Good : V → Prop) {A : ℕ → Type*} (J : Finset ℕ) (p : V → ℝ)
    (S : ∀ j, Finset (A j)) (R : ∀ j, A j → V → Prop) (lo hi : ℕ → ℝ)
    (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hne : ∀ j ∈ J, (S j).Nonempty) (hl : ∀ j ∈ J, 0 < lo j)
    (hu : ∀ j ∈ J, 0 ≤ hi j)
    (h1 : ∀ j ∈ J, ∀ a ∈ S j, lo j ≤ event p (R j a))
    (h2 : ∀ j ∈ J, ∀ a ∈ S j, ∀ b ∈ S j, a ≠ b →
      event p (fun v => R j a v ∧ R j b v) ≤ hi j)
    (hsmall : ∑ j ∈ J, (1 / ((S j).card * lo j) + (hi j / (lo j)^2 - 1)) < ∑ v, if Good v then p v else 0) :
    ∃ v, 0 < p v ∧ Good v ∧ ∀ j ∈ J, ∃ a ∈ S j, R j a v := by
  let X (j : ℕ) := count (S j) (R j)
  let μ (j : ℕ) := ∑ v, p v * (X j v : ℝ)
  let δ (j : ℕ) := hi j / (lo j)^2 - 1
  have hlow (j : ℕ) (hj : j ∈ J) : (S j).card * lo j ≤ μ j := by
    unfold μ X
    rw [mean_count]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (h1 j hj)
  have hpos (j : ℕ) (hj : j ∈ J) : 0 < (S j).card * lo j :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr (hne j hj))) (hl j hj)
  have hμ (j : ℕ) (hj : j ∈ J) : 0 < μ j := lt_of_lt_of_le (hpos j hj) (hlow j hj)
  have hfact (j : ℕ) (hj : j ∈ J) :
      ∑ v, p v * ((X j v : ℝ) * ((X j v : ℝ) - 1)) ≤ (1 + δ j) * μ j ^ 2 := by
    refine (factorial_count_le p (S j) (R j) (hu j hj) (h2 j hj)).trans ?_
    have hjpos := hl j hj
    unfold δ
    rw [add_sub_cancel]
    calc
      _ = hi j / lo j ^ 2 * ((S j).card * lo j)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos j hj).le (hlow j hj) 2)
        (div_nonneg (hu j hj) (sq_nonneg _))
  have hsum : ∑ j ∈ J, (1 / μ j + δ j) < ∑ v, if Good v then p v else 0 := by
    refine lt_of_le_of_lt (sum_le_sum ?_) hsmall
    intro j hj
    exact add_le_add_left (one_div_le_one_div_of_le (hpos j hj) (hlow j hj)) _
  obtain ⟨v, hv, hg, hall⟩ := exists_all_positive_on Good J p X μ δ hp ht hμ (fun _ _ => rfl)
    hfact hsum
  refine ⟨v, hv, hg, fun j hj => ?_⟩
  obtain ⟨a, ha⟩ := card_pos.mp (hall j hj)
  exact ⟨a, mem_filter.mp ha⟩

theorem exists_assignments {A : ℕ → Type*} (J : Finset ℕ) (p : V → ℝ)
    (S : ∀ j, Finset (A j)) (R : ∀ j, A j → V → Prop) (lo hi : ℕ → ℝ)
    (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hne : ∀ j ∈ J, (S j).Nonempty) (hl : ∀ j ∈ J, 0 < lo j)
    (hu : ∀ j ∈ J, 0 ≤ hi j)
    (h1 : ∀ j ∈ J, ∀ a ∈ S j, lo j ≤ event p (R j a))
    (h2 : ∀ j ∈ J, ∀ a ∈ S j, ∀ b ∈ S j, a ≠ b →
      event p (fun v => R j a v ∧ R j b v) ≤ hi j)
    (hsmall : ∑ j ∈ J, (1 / ((S j).card * lo j) + (hi j / (lo j)^2 - 1)) < 1) :
    ∃ v, 0 < p v ∧ ∀ j ∈ J, ∃ a ∈ S j, R j a v := by
  obtain ⟨v,hv,_,hall⟩ := exists_assignments_on (fun _ => True) J p S R lo hi hp ht hne hl hu h1 h2
    (by simpa [ht] using hsmall)
  exact ⟨v,hv,hall⟩

section Paths

open Equiv OrbitPath OrbitLists

variable {α : Type*} {h : Perm α} {k i : ℕ}

/-- A single prescribed image of an injective tuple. -/
def maps (v : Perm α) (x y : Fin k ↪ α) : Prop :=
  ∀ t, v (x t) = y t

private def join (x y : Fin k ↪ α) (hd : Disjoint (Set.range x) (Set.range y)) :
    Fin (k+k) ↪ α :=
  finSumFinEquiv.symm.toEmbedding.trans
    (sumEmbeddingEquivProdEmbeddingDisjoint.symm ⟨(x,y), hd⟩)

private theorem maps_join {x y x' y' : Fin k ↪ α} {v : Perm α}
    (hx : Disjoint (Set.range x) (Set.range x'))
    (hy : Disjoint (Set.range y) (Set.range y'))
    (a : maps v x y) (b : maps v x' y') : maps v (join x x' hx) (join y y' hy) := by
  intro t
  change v (sumEmbeddingEquivProdEmbeddingDisjoint.symm ⟨(x,x'),hx⟩
    (finSumFinEquiv.symm t)) = sumEmbeddingEquivProdEmbeddingDisjoint.symm
      ⟨(y,y'),hy⟩ (finSumFinEquiv.symm t)
  cases finSumFinEquiv.symm t with
  | inl r => exact a r
  | inr r => exact b r

private theorem preimage_disjoint {x y x' y' : Fin k ↪ α} {v : Perm α}
    (a : maps v x y) (b : maps v x' y') (hy : Disjoint (Set.range y) (Set.range y')) :
    Disjoint (Set.range x) (Set.range x') := by
  apply Set.disjoint_left.mpr
  rintro z ⟨t, rfl⟩ ⟨s, he⟩
  exact Set.disjoint_left.mp hy ⟨t, (a t).symm⟩ ⟨s, by rw [← b, he]⟩

/-- Two prescriptions on disjoint images reduce to one prescription of
length `k+k`. If they cannot both occur, their joint mass vanishes. -/
theorem joint_le (p : V → ℝ) (v : V → Perm α) (hp : ∀ z, 0 ≤ p z)
    {u : ℝ} (hu : 0 ≤ u)
    (h2 : ∀ x y : Fin (k+k) ↪ α, event p (fun z => maps (v z) x y) ≤ u)
    {x y x' y' : Fin k ↪ α}
    (hd : ∀ z, maps (v z) x y → maps (v z) x' y' →
      Disjoint (Set.range y) (Set.range y')) :
    event p (fun z => maps (v z) x y ∧ maps (v z) x' y') ≤ u := by
  by_cases h0 : ∃ z, maps (v z) x y ∧ maps (v z) x' y'
  · obtain ⟨z, a, b⟩ := h0
    have hy := hd z a b
    have hx := preimage_disjoint a b hy
    refine le_trans ?_ (h2 (join x x' hx) (join y y' hy))
    unfold event
    refine sum_le_sum fun w _ => ?_
    by_cases hw : maps (v w) x y ∧ maps (v w) x' y'
    · rw [ite_eq_left hw, ite_eq_left (maps_join hx hy hw.1 hw.2)]
    · rw [ite_eq_right hw]
      split
      · exact hp w
      · exact le_rfl
  · have he (z : V) : ¬(maps (v z) x y ∧ maps (v z) x' y') := fun a => h0 ⟨z,a⟩
    simpa [event, he] using hu

/-- Shift the list by one place to put the fixed letter at the other end. -/
def rotate (x : Fin (2*i+1) ↪ α) : Fin (2*i+1) ↪ α :=
  (finRotate (2*i+1)).toEmbedding.trans x

theorem path_of_maps {x y : Fin (2*i+1) ↪ α} {v : Perm α}
    (hx : Left h x) (hy : Left h y) (hv : maps v (rotate x) y) :
    IsPath h (v*h*v⁻¹) y := by
  have hconj (t : Fin (2*i+1)) :
      (v*h*v⁻¹) (y t) = v (h (x (finRotate (2*i+1) t))) := by
    rw [← hv t, Perm.mul_apply, Perm.mul_apply, show ∀ z, v⁻¹ (v z) = z from fun z => v.symm_apply_apply z]
    rfl
  refine ⟨hy.1, ?_, hy.2, ?_⟩
  · rw [hconj]
    refine Eq.trans ?_ (hv _)
    change v (h (x (finRotate _ _))) = v (x (finRotate _ _))
    rw [finRotate_last, hx.1]
  · intro j hj
    rw [hconj]
    refine Eq.trans ?_ (hv _)
    change v (h (x (finRotate _ ⟨2*j, _⟩))) = v (x (finRotate _ ⟨2*j+1, _⟩))
    rw [finRotate_of_lt (show 2*j < 2*i by omega),
      finRotate_of_lt (show 2*j+1 < 2*i by omega), hx.2 j hj]

private abbrev Half (h : Perm α) (i : ℕ) := {x : Fin (2*i+1) ↪ α // Left h x}

private def prescribed (a : Half h i × Half h i) (v : Perm α) : Prop :=
  maps v (rotate a.1.val) a.2.val

private theorem prescribed_disjoint (hh : h^2 = 1) {v : Perm α}
    {a b : Half h i × Half h i} (hne : a ≠ b)
    (ha : prescribed a v) (hb : prescribed b v) :
    Disjoint (Set.range a.2.val) (Set.range b.2.val) := by
  have P := path_of_maps a.1.property a.2.property (v := v) ha
  have Q := path_of_maps b.1.property b.2.property (v := v) hb
  refine P.disjoint Q hh (by rw [conj_pow, hh, mul_one, mul_inv_cancel]) ?_
  intro he
  apply hne
  refine Prod.ext (Subtype.ext (Function.Embedding.ext fun t => ?_)) (Subtype.ext he)
  obtain ⟨s, rfl⟩ := (finRotate (2*i+1)).surjective t
  apply v.injective
  exact (ha s).trans ((congrArg (fun f : Fin (2*i+1) ↪ α => f s) he).trans (hb s).symm)

variable [Fintype α]

/-- Number of lists satisfying the constraints of the first matching. -/
def listCount (h : Perm α) (i : ℕ) : ℕ := Fintype.card (Half h i)

/-- Simultaneously realise all odd paths in the support of a tuple law.
Here `i` indexes paths of length `2*i+1` in vertices. The lower and upper
bounds respectively apply to one and two prescribed injective tuples.
The displayed sum is the finite error budget in line 615 of the paper. -/
theorem exists_paths_on (Good : V → Prop) (h : Perm α) (hh : h ^ 2 = 1) (I : Finset ℕ) (p : V → ℝ)
    (v : V → Perm α) (lo hi : ℕ → ℝ)
    (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hne : ∀ i ∈ I, 0 < listCount h i)
    (hl : ∀ i ∈ I, 0 < lo i) (hu : ∀ i ∈ I, 0 ≤ hi i)
    (h1 : ∀ i ∈ I, ∀ x y : Fin (2*i+1) ↪ α, lo i ≤ event p (fun z => maps (v z) x y))
    (h2 : ∀ i ∈ I, ∀ x y : Fin ((2*i+1)+(2*i+1)) ↪ α,
      event p (fun z => maps (v z) x y) ≤ hi i)
    (hsmall : ∑ i ∈ I, (1 / ((listCount h i : ℝ)^2 * lo i) + (hi i / (lo i)^2 - 1)) < ∑ z, if Good z then p z else 0) :
    ∃ z, 0 < p z ∧ Good z ∧ ∀ i ∈ I, ∃ y : Fin (2*i+1) ↪ α, IsPath h (v z*h*(v z)⁻¹) y := by
  let S (i : ℕ) := (univ : Finset (Half h i × Half h i))
  let R (i : ℕ) (a : Half h i × Half h i) (z : V) := prescribed a (v z)
  have hcard (i : ℕ) : (S i).card = listCount h i ^ 2 := by
    rw [show S i = univ from rfl, card_univ, Fintype.card_prod, sq]
    rfl
  have hn (i : ℕ) (hi' : i ∈ I) : (S i).Nonempty := by
    rw [← card_pos, hcard]
    exact pow_pos (hne i hi') _
  have herr : ∑ i ∈ I, (1 / ((S i).card * lo i) + (hi i / (lo i)^2 - 1)) < ∑ z, if Good z then p z else 0 := by
    simpa only [hcard, Nat.cast_pow] using hsmall
  have hR (i : ℕ) (hi' : i ∈ I) (a : Half h i × Half h i) (_ : a ∈ S i)
      (b : Half h i × Half h i) (_ : b ∈ S i) (hab : a ≠ b) :
      event p (fun z => R i a z ∧ R i b z) ≤ hi i :=
    joint_le p v hp (hu i hi') (h2 i hi') (x := rotate a.1.val) (y := a.2.val)
      (x' := rotate b.1.val) (y' := b.2.val) (fun _ => prescribed_disjoint hh hab)
  obtain ⟨z,hz,hg,hall⟩ := exists_assignments_on Good I p S R lo hi hp ht hn hl hu
    (fun i hi' a _ => h1 i hi' (rotate a.1.val) a.2.val) hR herr
  refine ⟨z, hz, hg, fun i hi' => ?_⟩
  obtain ⟨a,_,ha⟩ := hall i hi'
  exact ⟨a.2.val, path_of_maps a.1.property a.2.property ha⟩

theorem exists_paths (h : Perm α) (hh : h ^ 2 = 1) (I : Finset ℕ) (p : V → ℝ)
    (v : V → Perm α) (lo hi : ℕ → ℝ)
    (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hne : ∀ i ∈ I, 0 < listCount h i)
    (hl : ∀ i ∈ I, 0 < lo i) (hu : ∀ i ∈ I, 0 ≤ hi i)
    (h1 : ∀ i ∈ I, ∀ x y : Fin (2*i+1) ↪ α, lo i ≤ event p (fun z => maps (v z) x y))
    (h2 : ∀ i ∈ I, ∀ x y : Fin ((2*i+1)+(2*i+1)) ↪ α,
      event p (fun z => maps (v z) x y) ≤ hi i)
    (hsmall : ∑ i ∈ I, (1 / ((listCount h i : ℝ)^2 * lo i) + (hi i / (lo i)^2 - 1)) < 1) :
    ∃ z, 0 < p z ∧ ∀ i ∈ I, ∃ y : Fin (2*i+1) ↪ α, IsPath h (v z*h*(v z)⁻¹) y := by
  obtain ⟨v,hv,_,hall⟩ := exists_paths_on (fun _ => True) h hh I p v lo hi hp ht hne hl hu h1 h2
    (by simpa [ht] using hsmall)
  exact ⟨v,hv,hall⟩

end Paths

end Six.OrbitCount
