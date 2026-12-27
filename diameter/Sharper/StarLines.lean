import StarBase

/-! Line means for the common-output product. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.StarLines
open Core StarBase

variable {I P : Type} {n : ℕ} [NeZero n] [Fintype I]

/-- Regrouping the independent letters into blocks preserves every mean. -/
theorem ex_curry [Fintype P] (f : (I → Input P n) → ℝ) :
    ((unif (Input (I × P) n)).ex fun w => f (Function.curry w)) =
      (unif (I → Input P n)).ex f :=
  ex_unif_equiv (Equiv.curry I P (Fin n)) f

/-- Discarding a block leaves the uniform law on all other blocks. -/
theorem ex_rest [Fintype P] [DecidableEq I] (c : I) (f : (Rest c → Input P n) → ℝ) :
    ((unif (I → Input P n)).ex fun w => f (fun i => w i.val)) =
      (unif (Rest c → Input P n)).ex f := by
  refine (ex_unif_equiv (Equiv.funSplitAt c (Input P n)) (fun t => f t.2)).trans ?_
  rw [ex_unif_pair]
  exact Law.ex_const (unif (Input P n)) ((unif (Rest c → Input P n)).ex f)

theorem ex_flat_rest [Fintype P] [DecidableEq I] (c : I) (f : (Rest c → Input P n) → ℝ) :
    ((unif (Input (I × P) n)).ex fun w => f (fun i => Function.curry w i.val)) =
      (unif (Rest c → Input P n)).ex f :=
  (ex_curry (fun w : I → Input P n => f (fun i => w i.val))).trans (ex_rest c f)

variable [DecidableEq I] [DecidableEq P]

omit [Fintype I] [NeZero n] in
lemma block_update (w : Input (I × P) n) (c : I) (p : P) (x : Fin n) :
    Function.curry (Function.update w (c,p) x) c =
      Function.update (Function.curry w c) p x := by
  funext j
  simp [Function.curry, Function.update_apply]

omit [Fintype I] [NeZero n] in
lemma rest_update (w : Input (I × P) n) (c : I) (p : P) (x : Fin n) (i : Rest c) :
    Function.curry (Function.update w (c,p) x) i.val = Function.curry w i.val := by
  funext j
  simp [Function.curry, i.property]

/-- The varying letter enters exactly one factor of the product. -/
theorem line_eq (F : Arr P n) (w : Input (I × P) n) (c : I) (p : P) :
    ((unif (Fin n)).ex fun x => Jflat I F (Function.update w (c,p) x)) =
      (unif (Fin n)).ex fun a =>
        ((unif (Fin n)).ex fun x => F (Function.update (Function.curry w c) p x) a) *
          ∏ i : Rest c, F (Function.curry w i.val) a := by
  unfold Jflat J
  rw [Law.ex_comm _ _ (fun x a =>
    ∏ i, F (Function.curry (Function.update w (c,p) x) i) a)]
  apply Law.ex_congr
  intro a
  rw [← Law.ex_mul_const]
  apply Law.ex_congr
  intro x
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ c, block_update]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [rest_update]

/-- A line in block c is bounded by its one-factor bound times the product
averaged over the common output after discarding that block. -/
theorem line_le {F : Arr P n} {A : ℝ} (hF : ∀ z a, 0 ≤ F z a)
    (hline : ∀ z p a, ((unif (Fin n)).ex fun x => F (Function.update z p x) a) ≤ A)
    (w : Input (I × P) n) (c : I) (p : P) :
    ((unif (Fin n)).ex fun x => Jflat I F (Function.update w (c,p) x)) ≤
      A * J (Rest c) F (fun i => Function.curry w i.val) := by
  rw [line_eq, J, ← Law.ex_const_mul]
  apply Law.ex_mono
  intro a
  exact mul_le_mul_of_nonneg_right (hline _ _ _) (prod_nonneg fun _ _ => hF _ _)


end Diameter250.Faster.Independent.StarLines
end
