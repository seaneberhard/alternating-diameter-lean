import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# Squared masses of the sections in the fourth moment

Paper, lines 401–406 and 423–434.  A placement specifies the position of
each letter of U, so it is an embedding of U into the coordinate set.
The incidence count below sums over all orderings of the letters.
-/

open Finset
open scoped Classical

noncomputable section
namespace Six.MomentPlacement

variable {n q : ℕ}

/-- The image of an injective tuple. -/
def letters (y : Fin q ↪ Fin n) : Finset (Fin n) := univ.map y

@[simp] theorem card_letters (y : Fin q ↪ Fin n) : (letters y).card = q := by
  simp [letters]

/-- Squared norm of the section for a given placement. -/
def a (f : (Fin q ↪ Fin n) → ℝ) (U : Finset (Fin n)) (φ : ↥U ↪ Fin q) : ℝ :=
  ∑ y : Fin q ↪ Fin n, if ∀ u : ↥U, y (φ u) = u.val then f y ^ 2 else 0

theorem a_nonneg (f : (Fin q ↪ Fin n) → ℝ) (U : Finset (Fin n)) (φ : ↥U ↪ Fin q) :
    0 ≤ a f U φ := by
  unfold a
  exact sum_nonneg fun y _ => by split <;> [exact sq_nonneg _; exact le_rfl]

/-- A tuple containing U determines just one placement. -/
theorem placement_unique (y : Fin q ↪ Fin n) (U : Finset (Fin n)) (h : U ⊆ letters y) :
    ∃! φ : ↥U ↪ Fin q, ∀ u : ↥U, y (φ u) = u.val := by
  have hy : ∀ u : ↥U, ∃ i, y i = u.val := fun u => by
    obtain ⟨i, _, hi⟩ := mem_map.mp (h u.property)
    exact ⟨i, hi⟩
  let p : ↥U → Fin q := fun u => (hy u).choose
  have hp : ∀ u, y (p u) = u.val := fun u => (hy u).choose_spec
  have inj : Function.Injective p := fun u v huv =>
    Subtype.ext ((hp u).symm.trans ((congrArg y huv).trans (hp v)))
  refine ⟨⟨p, inj⟩, hp, ?_⟩
  intro ψ hψ
  exact Function.Embedding.ext (fun u => y.injective ((hψ u).trans (hp u).symm))

theorem sum_placement (f : (Fin q ↪ Fin n) → ℝ) (U : Finset (Fin n)) :
    (∑ φ : ↥U ↪ Fin q, a f U φ) = ∑ y with U ⊆ letters y, f y ^ 2 := by
  unfold a
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : U ⊆ letters y
  · obtain ⟨φ, hφ, huniq⟩ := placement_unique y U h
    rw [ite_eq_left h, sum_eq_single_of_mem φ (mem_univ _), ite_eq_left hφ]
    intro ψ _ hψ
    exact ite_eq_right (fun e => hψ (huniq ψ e))
  · rw [ite_eq_right h]
    refine sum_eq_zero fun φ _ => ite_eq_right fun e => h ?_
    intro x hx
    exact mem_map.mpr ⟨φ ⟨x, hx⟩, mem_univ _, e ⟨x, hx⟩⟩

/-- Each tuple contributes once for every s-subset of its allowed letters. -/
theorem placement_count (f : (Fin q ↪ Fin n) → ℝ) (A : Finset (Fin n)) (s : ℕ) :
    (∑ U ∈ A.powersetCard s, ∑ φ : ↥U ↪ Fin q, a f U φ) =
      ∑ y, ((A ∩ letters y).card.choose s : ℝ) * f y ^ 2 := by
  simp_rw [sum_placement, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have h : (A.powersetCard s).filter (fun U => U ⊆ letters y) =
      (A ∩ letters y).powersetCard s := by
    ext U
    rw [mem_filter, mem_powersetCard, mem_powersetCard, subset_inter_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [← sum_filter, h, sum_const, card_powersetCard, nsmul_eq_mul]

/-- When f vanishes off the allowed alphabet, the first moment is exact. -/
theorem mean_placement (f : (Fin q ↪ Fin n) → ℝ) (A : Finset (Fin n)) (s : ℕ)
    (hunit : (∑ y, f y ^ 2) = 1) (hoff : ∀ y, f y ≠ 0 → letters y ⊆ A) :
    (∑ U ∈ A.powersetCard s, ∑ φ : ↥U ↪ Fin q, a f U φ) / (A.card.choose s : ℝ) =
      (q.choose s : ℝ) / (A.card.choose s : ℝ) := by
  rw [placement_count]
  have he : (∑ y, ((A ∩ letters y).card.choose s : ℝ) * f y ^ 2) =
      ∑ y, (q.choose s : ℝ) * f y ^ 2 := by
    refine sum_congr rfl fun y _ => ?_
    by_cases h : f y = 0
    · simp [h]
    · rw [inter_eq_right.mpr (hoff y h), card_letters]
  rw [he, ← mul_sum, hunit, mul_one]

/-- Both placements can be summed without an extra ordering factor. -/
theorem placement_pair_le (f : (Fin q ↪ Fin n) → ℝ) (U : Finset (Fin n))
    (hunit : (∑ y, f y ^ 2) ≤ 1) :
    (∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q, a f U φ * a f U ψ) ≤
      ∑ φ : ↥U ↪ Fin q, a f U φ := by
  have h : (∑ ψ : ↥U ↪ Fin q, a f U ψ) ≤ 1 := by
    rw [sum_placement]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun y _ _ => sq_nonneg (f y))).trans hunit
  refine sum_le_sum fun φ _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (a_nonneg f U φ) h

theorem sum_placement_pair (f : (Fin q ↪ Fin n) → ℝ) (A : Finset (Fin n)) (s : ℕ)
    (hunit : (∑ y, f y ^ 2) ≤ 1) :
    (∑ U ∈ A.powersetCard s, ∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q,
      a f U φ * a f U ψ) ≤ (q.choose s : ℝ) := by
  refine (sum_le_sum fun U _ => placement_pair_le f U hunit).trans ?_
  rw [placement_count]
  calc
    _ ≤ ∑ y, (q.choose s : ℝ) * f y ^ 2 := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Nat.cast_le.mpr (Nat.choose_le_choose s
        ((card_le_card inter_subset_right).trans_eq (card_letters y)))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hunit

theorem mean_placement_pair (f : (Fin q ↪ Fin n) → ℝ) (A : Finset (Fin n)) (s : ℕ)
    (hunit : (∑ y, f y ^ 2) ≤ 1) :
    (∑ U ∈ A.powersetCard s, ∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q,
      a f U φ * a f U ψ) / (A.card.choose s : ℝ) ≤
        (q.choose s : ℝ) / (A.card.choose s : ℝ) :=
  div_le_div_of_nonneg_right (sum_placement_pair f A s hunit) (Nat.cast_nonneg _)

/-- Clearing denominators gives an integer inequality even in the degenerate cases. -/
theorem choose_mul_pow_le {F N : ℕ} (h : F ≤ N) (s : ℕ) :
    F.choose s * N ^ s ≤ N.choose s * F ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsub : (F - s) * N ≤ (N - s) * F := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm N F]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left s h) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
    calc
      F.choose (s+1) * N ^ (s+1) * (s+1) =
          F.choose s * N ^ s * ((F - s) * N) := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm _ N,
          Nat.mul_right_comm _ (N ^ s), Nat.choose_succ_right_eq]
        ac_rfl
      _ ≤ N.choose s * F ^ s * ((N - s) * F) := Nat.mul_le_mul ih hsub
      _ = N.choose (s+1) * F ^ (s+1) * (s+1) := by
        rw [pow_succ, ← Nat.mul_assoc (N.choose (s+1)), Nat.mul_right_comm _ F,
          Nat.mul_right_comm _ (F ^ s) (s+1), Nat.choose_succ_right_eq]
        ac_rfl

/-- Sampling an s-subset without replacement is bounded by s independent draws. -/
theorem choose_ratio_le_pow {F N : ℕ} (h : F ≤ N) (s : ℕ) :
    (F.choose s : ℝ) / (N.choose s : ℝ) ≤ ((F : ℝ) / N) ^ s := by
  by_cases hs : s = 0
  · simp [hs]
  by_cases hN : s ≤ N
  · have hc : (0 : ℝ) < N.choose s := Nat.cast_pos.mpr (Nat.choose_pos hN)
    have hp : (0 : ℝ) < N := Nat.cast_pos.mpr ((Nat.pos_of_ne_zero hs).trans_le hN)
    rw [div_pow, div_le_div_iff₀ hc (pow_pos hp s), mul_comm ((F : ℝ) ^ s)]
    exact_mod_cast choose_mul_pow_le h s
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hN), Nat.cast_zero, div_zero]
    positivity

end Six.MomentPlacement
