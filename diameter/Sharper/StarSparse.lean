import StarBase
import StarProd

/-!
A positive star has a common output in the support of every factor.
For each output, independence raises the one-block probability to
the number of blocks. The union bound costs only the number of outputs.
-/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.StarSparse
open Core StarBase

variable {P : Type} {n : ℕ} [NeZero n]
  (I : Type) [Fintype I] {F H : Arr P n} {A T : ℝ}

theorem common_output (hF : ∀ z a, 0 ≤ F z a)
    (w : I → Input P n) (hw : 0 < J I F w) :
    ∃ a, ∀ i, 0 < F (w i) a := by
  obtain ⟨a, ha⟩ := (unif (Fin n)).exists_ex_le (fun a => ∏ i, F (w i) a)
  have hp : 0 < ∏ i, F (w i) a := hw.trans_le ha
  refine ⟨a, fun i => lt_of_le_of_ne (hF (w i) a) ?_⟩
  intro h
  exact hp.ne' (prod_eq_zero (f := fun j => F (w j) a) (mem_univ i) h.symm)

variable [Fintype P]

/-- Keep the actual support probabilities when they vary with the output. -/
theorem support_bound (hF : ∀ z a, 0 ≤ F z a) :
    (unif (I → Input P n)).pr (fun w => 0 < J I F w) ≤
      ∑ a, ((unif (Input P n)).pr (fun z => 0 < F z a)) ^ Fintype.card I := by
  let E (a : Fin n) (w : I → Input P n) := ∀ i, 0 < F (w i) a
  refine ((unif (I → Input P n)).pr_mono (common_output I hF)).trans ?_
  refine ((unif (I → Input P n)).pr_exists_le E).trans_eq ?_
  exact sum_congr rfl fun a _ => pr_unif_forall (ι := I) (fun z => 0 < F z a)

/-- Markov's inequality is applied before taking the independent copies. -/
theorem sparse (hF : ∀ z a, 0 ≤ F z a) (hH : ∀ z a, 0 ≤ H z a)
    (hmean : ∀ a, (unif (Input P n)).ex (fun z => H z a) ≤ A)
    (hcut : ∀ z a, 0 < F z a → T ≤ H z a) (hT : 0 < T) :
    (unif (I → Input P n)).ex (fun w => if 0 < J I F w then (1 : ℝ) else 0) ≤
      (n : ℝ) * (A / T) ^ Fintype.card I := by
  rw [Law.ex_ite _ (fun w => 0 < J I F w) 1 0, mul_one, mul_zero, add_zero]
  refine (support_bound I hF).trans ?_
  calc
    _ ≤ ∑ _a : Fin n, (A / T) ^ Fintype.card I := by
      apply sum_le_sum
      intro a _
      refine pow_le_pow_left₀ (Law.pr_nonneg _ _) ?_ _
      refine ((unif (Input P n)).pr_mono (fun z => hcut z a)).trans ?_
      refine ((unif (Input P n)).pr_ge_le (φ := fun z => H z a)
        (fun z => hH z a) hT).trans ?_
      exact div_le_div_of_nonneg_right (hmean a) hT.le
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Diameter250.Faster.Independent.StarSparse
end
