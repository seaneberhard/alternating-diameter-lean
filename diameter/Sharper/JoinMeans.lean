import OpenCore

/-!
# Uniform means for joining two kernels at one letter

In the repeated-grid argument the two input blocks are drawn independently.
The shared letter is summed over in the joint kernel. The factor n in left
converts that sum to a uniform mean. Apply weight_joint with H = ker X τ.
No positivity or invariance assumption enters these identities.
-/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.JoinMeans
open Diameter250.Faster.Independent.Core

theorem ex_prod_equiv {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (e : X × Y ≃ Z) (F : Z → ℝ) :
    (unif Z).ex F = (unif X).ex fun x => (unif Y).ex fun y => F (e (x,y)) :=
  (ex_unif_equiv e F).symm.trans (ex_unif_pair _)

variable {n : ℕ} {P : Type} [Fintype P] [NeZero n] [DecidableEq P]

theorem ex_branch (c : P) (F : Input (Branch c) n → ℝ) :
    (unif (Input (Branch c) n)).ex F =
      (unif (Input P n)).ex fun x =>
        (unif (Input (Rest c) n)).ex fun y => F (Sum.elim x y) :=
  ex_prod_equiv (Equiv.sumArrowEquivProdArrow P (Rest c) (Fin n)).symm F

theorem ex_branch_comp (c : P) (F : Input P n → Input (Rest c) n → ℝ) :
    ((unif (Input (Branch c) n)).ex fun z => F (z ∘ Sum.inl) (z ∘ Sum.inr)) =
      (unif (Input P n)).ex fun x => (unif (Input (Rest c) n)).ex fun y => F x y :=
  ex_branch c (fun z => F (z ∘ Sum.inl) (z ∘ Sum.inr))

/-- Inverse of reading coordinate c and restricting to its complement. -/
def fillEquiv (c : P) : Fin n × Input (Rest c) n ≃ Input P n where
  toFun p := fill c p.1 p.2
  invFun z := (z c, fun j => z j.val)
  left_inv p := by
    apply Prod.ext
    · simp [fill]
    · funext j
      simp [fill, j.property]
  right_inv z := by
    funext j
    by_cases h : j = c <;> simp [fill, h]

theorem ex_fill (c : P) (F : Input P n → ℝ) :
    (unif (Input P n)).ex F =
      (unif (Fin n)).ex fun a =>
        (unif (Input (Rest c) n)).ex fun y => F (fill c a y) :=
  ex_prod_equiv (fillEquiv c) F

theorem ex_right (c : P) (H : Arr P n) :
    (unif (Fin n)).ex (right c H) = weight H :=
  (ex_fill c (fun z => ∑ i, H z i)).symm

omit [DecidableEq P] in
theorem ex_left_mul (H : Arr P n) (f : Fin n → ℝ) :
    ((unif (Fin n)).ex fun a => left H a * f a) =
      (unif (Input P n)).ex fun x => ∑ a, H x a * f a := by
  rw [Law.ex_sum _ univ (fun a x => H x a * f a),
    sum_eq_card_mul_ex_unif, Fintype.card_fin, ← Law.ex_const_mul]
  apply Law.ex_congr
  intro a
  rw [left, Law.ex_mul_const, mul_assoc]

omit [DecidableEq P] in
theorem ex_left (H : Arr P n) :
    (unif (Fin n)).ex (left H) = weight H := by
  simpa only [mul_one, weight] using ex_left_mul H (fun _ => 1)

/-- General product rule for the two blocks. R can be a row sum, an
error, or any other scalar test depending on the second block and a. -/
theorem ex_branch_pair (c : P) (H : Arr P n) (R : Fin n → Input (Rest c) n → ℝ) :
    ((unif (Input (Branch c) n)).ex fun z =>
        ∑ a, H (z ∘ Sum.inl) a * R a (z ∘ Sum.inr)) =
      (unif (Fin n)).ex fun a => left H a * (unif (Input (Rest c) n)).ex (R a) := by
  rw [ex_left_mul, ex_branch c]
  apply Law.ex_congr
  intro x
  change ((unif (Input (Rest c) n)).ex fun y => ∑ a, H x a * R a y) = _
  rw [Law.ex_sum _ univ (fun a y => H x a * R a y)]
  exact sum_congr rfl fun a _ => Law.ex_const_mul _ _ _

theorem weight_joint (c : P) (H : Arr P n) :
    weight (joint c H) =
      (unif (Fin n)).ex fun a => left H a * right c H a := by
  refine Eq.trans ?_ (ex_branch_pair c H (fun a y => ∑ i, H (fill c a y) i))
  unfold weight
  apply Law.ex_congr
  intro z
  simp only [joint, Finset.mul_sum]
  rw [Finset.sum_comm]


end Diameter250.Faster.Independent.JoinMeans
end
