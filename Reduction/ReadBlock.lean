import Reduction.DirectBlock
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The positive expansion of the one-block kernel in Section 10. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading

/-- The probability that a uniform f-set contains a specified letters
and misses b others, with all a+b letters distinct. -/
private def prescribed (n f a b : ℕ) : ℝ :=
  slots f a * slots (n-f) b / slots n (a+b)

private lemma slots_step (n a : ℕ) :
    slots n (a+1) = ((n:ℝ)-a)*slots n a := by
  unfold slots
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt a n with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero, mul_zero, mul_zero]

/-- Split on whether the next distinct letter belongs to the set. -/
private lemma prescribed_step {n f a b : ℕ} (hf : f ≤ n) (h : a+b+1 ≤ n) :
    prescribed n f a b = prescribed n f (a+1) b + prescribed n f a (b+1) := by
  unfold prescribed
  rw [show a+1+b = a+b+1 by omega, show a+(b+1) = a+b+1 by omega, ← add_div,
    div_eq_div_iff (slots_pos (show a+b ≤ n by omega)).ne' (slots_pos h).ne',
    slots_step n (a+b), slots_step f a, slots_step (n-f) b, Nat.cast_sub hf, Nat.cast_add]
  ring

/-- Classify the extra marked letters by their exact set of misses. -/
private lemma marked {n f p : ℕ} (hf : f ≤ n) (S : Finset (Fin p))
    (a b : ℕ) (h : a+b+S.card ≤ n) :
    prescribed n f a b =
      ∑ A ∈ S.powerset, prescribed n f (a+S.card-A.card) (b+A.card) := by
  induction S using Finset.induction_on generalizing a b with
  | empty => simp
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at h
    rw [sum_powerset_insert hx, card_insert_of_notMem hx, prescribed_step hf (by omega),
      ih (a+1) b (by omega), ih a (b+1) (by omega)]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro A _
      rw [show a+1+S.card = a+(S.card+1) by omega]
    · apply sum_congr rfl
      intro A hA
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) hx),
        show a+(S.card+1)-(A.card+1) = a+S.card-A.card by omega,
        show b+1+A.card = b+(A.card+1) by omega]

/-- A block with p positions has nonnegative coefficients indexed by
the number of misses. This holds even if the required coverage is impossible. -/
theorem block_expansion {n f p : ℕ} (hf : f ≤ n) (hp : 2*p ≤ n) :
    ∃ c : ℕ → ℝ, (∀ m, 0 ≤ c m) ∧ ∀ S : Finset (Fin p),
      Direct.blockK n f p S.card = ∑ A ∈ S.powerset, c A.card := by
  refine ⟨fun m => prescribed n f (2*p-m) m, ?_, ?_⟩
  · intro m
    unfold prescribed slots
    positivity
  intro S
  have size : S.card ≤ p := by simpa using card_le_univ S
  have h := marked hf S (2*p-S.card) 0 (by omega)
  rw [show 2*p-S.card+S.card = 2*p by omega] at h
  simpa only [Nat.zero_add, prescribed, Nat.add_zero, show slots (n-f) 0 = 1 by simp [slots],
    mul_one, div_eq_mul_inv, Direct.blockK] using h

end Babai.Alt.Reading
end
