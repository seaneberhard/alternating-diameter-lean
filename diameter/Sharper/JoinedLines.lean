import OpenCore

/-!
## Line bounds under composition in Section 5

Use c for the input position of the second array occupied by the first
array's output. The free coordinates are the final output, every input in
the first copy (including c), and every input of the second copy except c.
For each line, sum over its free letter before summing over the joining
letter. For a free letter in the first copy the last sum then uses the
input bound at c of the second copy. This is why output bounds alone
would be insufficient. The bound is A² with counting measure on lines.
-/

noncomputable section
open Finset
namespace Diameter250.Faster.Independent.JoinedLines
open Diameter250.Faster.Independent.Core

variable {n : ℕ} {P : Type} [DecidableEq P] {A τ : ℝ} {X : Arr P n}

/-- The only estimate in the line calculation. The two factors may have
different bounds, and the free variable need not have the joining type. -/
lemma sum_product {I J : Type} [Fintype I] [Fintype J] {B : ℝ}
    (u : I → ℝ) (v : I → J → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hu' : (∑ i, u i) ≤ A) (hv : ∀ i, (∑ j, v i j) ≤ B) (hb : 0 ≤ B) :
    (∑ j, ∑ i, u i * v i j) ≤ A * B := by
  rw [sum_comm]
  calc
    _ ≤ ∑ i, u i * B := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hv i) (hu i)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hu' hb

lemma fill_update (c : P) (a b : Fin n) (y : Input (Rest c) n) :
    fill c a y = Function.update (fill c b y) c a := by
  funext i
  by_cases hi : i = c <;> simp [fill, Function.update_apply, hi]

lemma inl_change (c b : P) (z : Input (Branch c) n) (x : Fin n) :
    Function.update z (Sum.inl b) x ∘ Sum.inl =
      Function.update (z ∘ Sum.inl) b x := by
  funext i
  simp [Function.update_apply]

lemma inr_fixed (c b : P) (z : Input (Branch c) n) (x : Fin n) :
    Function.update z (Sum.inl b) x ∘ Sum.inr = z ∘ Sum.inr := by
  funext i
  simp [Function.update_apply]

lemma inl_fixed (c : P) (b : Rest c) (z : Input (Branch c) n) (x : Fin n) :
    Function.update z (Sum.inr b) x ∘ Sum.inl = z ∘ Sum.inl := by
  funext i
  simp [Function.update_apply]

lemma inr_change (c : P) (b : Rest c) (z : Input (Branch c) n) (a x : Fin n) :
    fill c a (Function.update z (Sum.inr b) x ∘ Sum.inr) =
      Function.update (fill c a (z ∘ Sum.inr)) b.val x := by
  funext i
  by_cases hi : i = c
  · subst i
    simp [fill, Function.update_apply, Ne.symm b.property]
  have eq : (⟨i,hi⟩ : Rest c) = b ↔ i = b.val := Subtype.ext_iff
  simp [fill, Function.update_apply, hi, eq]

/-- Nonnegative entries with bounded sums on all lines are closed under
joining, with the bound squared. -/
theorem joint_lines (c : P) (H : Arr P n)
    (hn : ∀ z i, 0 ≤ H z i)
    (ho : ∀ z, (∑ i, H z i) ≤ A)
    (hi : ∀ z b i, (∑ x, H (Function.update z b x) i) ≤ A)
    (hA : 0 ≤ A) :
    (∀ z, (∑ i, joint c H z i) ≤ A^2) ∧
    (∀ z b i, (∑ x, joint c H (Function.update z b x) i) ≤ A^2) := by
  rw [sq]
  constructor
  · intro z
    exact sum_product (H (z ∘ Sum.inl)) (fun a => H (fill c a (z ∘ Sum.inr)))
      (hn _) (ho _) (fun _ => ho _) hA
  intro z b i
  cases b with
  | inl b =>
    have hc : (∑ a, H (fill c a (z ∘ Sum.inr)) i) ≤ A := by
      apply le_trans _ (hi (fill c i (z ∘ Sum.inr)) c i)
      exact sum_le_sum fun a _ => by rw [fill_update c a i]
    simp only [joint, inl_change, inr_fixed]
    have h := sum_product (fun a => H (fill c a (z ∘ Sum.inr)) i)
      (fun a x => H (Function.update (z ∘ Sum.inl) b x) a)
      (fun _ => hn _ _) hc (fun a => hi _ b a) hA
    simpa only [mul_comm] using h
  | inr b =>
    simp only [joint, inl_fixed, inr_change]
    exact sum_product (H (z ∘ Sum.inl))
      (fun a x => H (Function.update (fill c a (z ∘ Sum.inr)) b.val x) i)
      (hn _) (ho _) (fun a => hi _ b.val i) hA

lemma more_sq (c : P) (X : Arr P n) (τ : ℝ) (z : Input (Branch c) n) (i : Fin n) :
    more c X τ z i ^ 2 = joint c (ker X τ) z i := by
  apply Real.sq_sqrt
  exact sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)

/-- The same bound holds for zero threshold. -/
theorem lines_more_nonneg (c : P) (hX : lines X A) (hτ : 0 ≤ τ) (hA : 0 ≤ A) :
    lines (more c X τ) (A^2) := by
  have hk (z : Input P n) (i : Fin n) : ker X τ z i ≤ X z i ^ 2 :=
    max_le (sq_nonneg _) (sub_le_self _ hτ)
  simp only [lines, more_sq]
  exact joint_lines c (ker X τ) (fun _ _ => le_max_left _ _)
    (fun z => (sum_le_sum fun i _ => hk z i).trans (hX.1 z))
    (fun z b i => (sum_le_sum fun a _ => hk (Function.update z b a) i).trans (hX.2 z b i))
    hA

theorem lines_more (c : P) (hX : lines X A) (hτ : 0 < τ) (hA : 0 ≤ A) :
    lines (more c X τ) (A^2) :=
  lines_more_nonneg c hX hτ.le hA

theorem more_sq_le (c : P) (hX : lines X A) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∀ z i, more c X τ z i ^ 2 ≤ A^2 := by
  intro z i
  exact (single_le_sum (f := fun j => more c X τ z j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans ((lines_more c hX hτ hA).1 z)


end Diameter250.Faster.Independent.JoinedLines
end
