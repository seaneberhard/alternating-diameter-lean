import OpenCore

/-!
The two marginal bounds for the tensor join. To estimate the left
marginal fix any input position c and exchange that input with a fresh
uniform letter. Summing the line estimate costs exactly the factor n
in Core.left. For Core.right the column estimate applies before averaging.
The left estimate needs a position c, including when the other inputs
form an empty tuple.
-/

noncomputable section
open Finset Equiv
namespace Diameter250.Faster.Independent.JoinBounds
open Diameter250.Faster.Independent.Core

variable {P : Type} {n : ℕ} {X : Arr P n} {A τ : ℝ}

theorem ker_nonneg (X : Arr P n) (τ : ℝ) (z : Input P n) (i : Fin n) :
    0 ≤ ker X τ z i := le_max_left _ _

theorem ker_le (X : Arr P n) (ht : 0 < τ) (z : Input P n) (i : Fin n) :
    ker X τ z i ≤ X z i ^ 2 :=
  max_le (sq_nonneg _) (sub_le_self _ ht.le)

theorem sum_ker_le (X : Arr P n) (ht : 0 < τ) (z : Input P n) :
    ∑ i, ker X τ z i ≤ ∑ i, X z i ^ 2 :=
  sum_le_sum fun i _ => ker_le X ht z i

variable [Fintype P] [NeZero n]

theorem weight_le (X : Arr P n) (ht : 0 < τ) : weight (ker X τ) ≤ mass X :=
  (unif (Input P n)).ex_mono (sum_ker_le X ht)

theorem left_nonneg (X : Arr P n) (τ : ℝ) (i : Fin n) :
    0 ≤ left (ker X τ) i :=
  mul_nonneg (Nat.cast_nonneg _) ((unif (Input P n)).ex_nonneg _
    (fun z => ker_nonneg X τ z i))

variable [DecidableEq P]

theorem mass_le (hl : lines X A) : mass X ≤ A :=
  (unif (Input P n)).ex_le_const hl.1

theorem right_nonneg (c : P) (X : Arr P n) (τ : ℝ) (i : Fin n) :
    0 ≤ right c (ker X τ) i :=
  (unif (Input (Rest c) n)).ex_nonneg _ fun y =>
    sum_nonneg fun j _ => ker_nonneg X τ (fill c i y) j

theorem right_le (c : P) (hl : lines X A) (ht : 0 < τ) (i : Fin n) :
    right c (ker X τ) i ≤ A :=
  (unif (Input (Rest c) n)).ex_le_const fun y =>
    (sum_ker_le X ht (fill c i y)).trans (hl.1 _)

/-- Updating any fixed coordinate by a fresh uniform letter preserves
the uniform input law. -/
theorem ex_update (c : P) (φ : Input P n → ℝ) :
    (unif (Input P n)).ex (fun z =>
      (unif (Fin n)).ex fun a => φ (Function.update z c a)) =
    (unif (Input P n)).ex φ := by
  let swapCell : Input P n × Fin n → Input P n × Fin n :=
    fun p => (Function.update p.1 c p.2, p.1 c)
  have invol : Function.Involutive swapCell := by
    rintro ⟨z,a⟩
    simp [swapCell]
  let e : Equiv.Perm (Input P n × Fin n) := ⟨swapCell, swapCell, invol, invol⟩
  have h := ex_unif_equiv e (fun p => φ p.1)
  rw [ex_unif_pair, ex_unif_pair] at h
  simp only [Law.ex_const] at h
  exact h

theorem sum_update (c : P) (φ : Input P n → ℝ) :
    (unif (Input P n)).ex (fun z => ∑ a : Fin n, φ (Function.update z c a)) =
      n * (unif (Input P n)).ex φ := by
  rw [← ex_update c φ, ← Law.ex_const_mul]
  apply Law.ex_congr
  intro z
  simpa only [Fintype.card_fin] using
    sum_eq_card_mul_ex_unif (fun a : Fin n => φ (Function.update z c a))

theorem left_le (c : P) (hl : lines X A) (ht : 0 < τ) (i : Fin n) :
    left (ker X τ) i ≤ A := by
  unfold left
  rw [← sum_update c (fun z => ker X τ z i)]
  apply Law.ex_le_const
  intro z
  exact (sum_le_sum fun a _ => ker_le X ht (Function.update z c a) i).trans (hl.2 z c i)


end Diameter250.Faster.Independent.JoinBounds
end
