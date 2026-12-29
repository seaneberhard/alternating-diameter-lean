import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! # Smoothing a single row

The estimates use counting measure. Each abstract multiplier is an upper
bound on a **squared** operator norm. There is no square-root loss in the
exponent of the final squared row distance. -/

namespace Ten.RowSmoothing
open Finset
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

def energy (f : A → ℝ) := ∑ x, f x ^ 2

def move (P : A → A → ℝ) (f : A → ℝ) (y : A) := ∑ x, f x * P x y

def dist (u : ℝ) (f : A → ℝ) : ℝ := energy (fun x => f x - u)

theorem minus (p : A → ℝ) (u : ℝ) (hp : ∑ x, p x = 1)
    (hu : (Fintype.card A : ℝ) * u = 1) :
    dist u p = energy p - u := by
  unfold dist energy
  have h (x : A) : (p x - u)^2 = p x ^ 2 - 2 * u * p x + u^2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp, sum_const,
    card_univ, nsmul_eq_mul]
  linear_combination u * hu

/-- Forgetting coordinates can only increase the uncentred sum of squares. -/
theorem project [DecidableEq B] (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) (r : A → B)
    (q : B → ℝ) (hq : ∀ y, q y = ∑ x, if r x = y then p x else 0) :
    energy p ≤ energy q := by
  have h (x : A) : p x ≤ q (r x) := by
    rw [hq]
    have hx := single_le_sum (s := univ) (f := fun z => if r z = r x then p z else 0)
      (fun z _ => by split <;> [exact hp _; exact le_rfl]) (mem_univ x)
    simpa using hx
  calc
    energy p ≤ ∑ x, p x * q (r x) := by
      apply sum_le_sum
      intro x _
      rw [sq]
      exact mul_le_mul_of_nonneg_left (h _) (hp _)
    _ = ∑ x, ∑ y, (if r x = y then p x else 0) * q y := by
      apply sum_congr rfl
      intro x _
      simp
    _ = energy q := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← sum_mul, ← hq, sq]

/-- Row control yields an operator estimate on the mean-zero space. -/
theorem frobenius (P : A → A → ℝ) (u D : ℝ) (hP : ∀ x, dist u (P x) ≤ D)
    (f : A → ℝ) (hf : ∑ x, f x = 0) :
    energy (move P f) ≤ ((Fintype.card A : ℝ)*D) * energy f := by
  calc
    energy (move P f) ≤ ∑ y, energy f * ∑ x, (P x y - u)^2 := by
      apply sum_le_sum
      intro y _
      have hm : move P f y = ∑ x, f x * (P x y - u) := by
        unfold move
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hf, zero_mul, sub_zero]
      rw [hm]
      exact sum_mul_sq_le_sq_mul_sq univ f _
    _ = (∑ x, dist u (P x)) * energy f := by
      rw [← mul_sum, mul_comm, sum_comm]
      rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
      exact le_trans (sum_le_sum fun x _ => hP x) (by simp)

structure Factor (A : Type*) [Fintype A] where
  M : A → A → ℝ
  c : ℝ
  nonneg : 0 ≤ c
  row : ∀ x, ∑ y, M x y = 1
  col : ∀ y, ∑ x, M x y = 1
  bound : ∀ f : A → ℝ, ∑ x, f x = 0 → energy (move M f) ≤ c * energy f

theorem move_sum (P : Factor A) (f : A → ℝ) :
    ∑ y, move P.M f y = ∑ x, f x := by
  unfold move
  rw [sum_comm]
  simp only [← mul_sum, P.row, mul_one]

theorem move_dist (P : Factor A) (p : A → ℝ) (u : ℝ)
    (hp : ∑ x, p x = 1) (hu : (Fintype.card A : ℝ) * u = 1) :
    dist u (move P.M p) ≤ P.c * dist u p := by
  have h : ∑ x, (p x - u) = 0 := by
    simp only [sum_sub_distrib, hp, sum_const, card_univ, nsmul_eq_mul, hu, sub_self]
  have he : (fun y => move P.M p y - u) = move P.M (fun x => p x - u) := by
    funext y
    simp only [move, sub_mul, sum_sub_distrib, ← mul_sum, P.col, mul_one]
  unfold dist
  rw [he]
  exact P.bound _ h

def applyAll (p : A → ℝ) : List (Factor A) → (A → ℝ)
  | [] => p
  | P :: l => applyAll (move P.M p) l

theorem smooth (p : A → ℝ) (l : List (Factor A)) (u : ℝ)
    (hp : ∑ x, p x = 1) (hu : (Fintype.card A : ℝ) * u = 1) :
    dist u (applyAll p l) ≤ (l.map Factor.c).prod * dist u p := by
  induction l generalizing p with
  | nil => simp [applyAll]
  | cons a l ih =>
    have hc : 0 ≤ (l.map Factor.c).prod := by
      apply List.prod_nonneg
      intro x hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact b.nonneg
    rw [applyAll, List.map_cons, List.prod_cons, mul_comm a.c, mul_assoc]
    exact (ih _ ((move_sum a p).trans hp)).trans
      (mul_le_mul_of_nonneg_left (move_dist a p u hp hu) hc)

theorem high [DecidableEq B] (p : A → ℝ) (l : List (Factor A)) (u : ℝ)
    (hp : ∑ x, p x = 1) (hu : (Fintype.card A : ℝ) * u = 1)
    (hu0 : 0 ≤ u) (hn : ∀ x, 0 ≤ p x) (r : A → B) (q : B → ℝ)
    (hq : ∀ y, q y = ∑ x, if r x = y then p x else 0)
    (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (hl : (l.map Factor.c).prod ≤ c ^ m)
    (D : ℝ) (hd : energy q ≤ D) :
    dist u (applyAll p l) ≤ c ^ m * D := by
  have h0 : 0 ≤ dist u p := sum_nonneg fun _ _ => sq_nonneg _
  refine (smooth p l u hp hu).trans (mul_le_mul hl ?_ h0 (pow_nonneg hc _))
  rw [minus p u hp hu]
  exact (sub_le_self _ hu0).trans ((project p hn r q hq).trans hd)

end
end Ten.RowSmoothing

