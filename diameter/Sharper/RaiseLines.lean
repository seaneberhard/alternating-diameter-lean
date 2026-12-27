import StarBase
import JoinBounds

/-! The line bounds in the normalisation used for the common-output product. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.RaiseLines
open Core StarBase

private lemma scaled_average {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (unif (Fin n)).ex (fun a => (n:ℝ) * f a) = ∑ a, f a := by
  rw [Law.ex_const_mul]
  simpa only [Fintype.card_fin] using (sum_eq_card_mul_ex_unif f).symm

/-- For a fixed output, average a single input line before averaging the
other inputs. This is the one place where a nonempty input set is needed. -/
theorem scaled {n : ℕ} [NeZero n] {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {X : Arr P n} {L : ℝ} (hx : lines X L) :
    (∀ z a, 0 ≤ (n:ℝ) * X z a ^ 2) ∧
    (∀ a, (unif (Input P n)).ex (fun z => (n:ℝ) * X z a ^ 2) ≤ L) ∧
    (∀ z, (unif (Fin n)).ex (fun a => (n:ℝ) * X z a ^ 2) ≤ L) ∧
    (∀ z p a, (unif (Fin n)).ex (fun x => (n:ℝ) * X (Function.update z p x) a ^ 2) ≤ L) ∧
    (∀ z a, (n:ℝ) * X z a ^ 2 ≤ L * n) := by
  refine ⟨fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨p⟩ := ‹Nonempty P›
    rw [Law.ex_const_mul, ← JoinBounds.sum_update p (fun z => X z a ^ 2)]
    exact (unif (Input P n)).ex_le_const (fun z => hx.2 z p a)
  · intro z
    rw [scaled_average (fun a => X z a ^ 2)]
    exact hx.1 z
  · intro z p a
    rw [scaled_average (fun x => X (Function.update z p x) a ^ 2)]
    exact hx.2 z p a
  · intro z a
    rw [mul_comm L]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (single_le_sum (f := fun i => X z i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a)).trans (hx.1 z)

end Diameter250.Faster.Independent.RaiseLines
end
