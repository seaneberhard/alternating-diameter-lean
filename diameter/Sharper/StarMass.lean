import StarBase
import StarProd
import Mathlib.Analysis.MeanInequalitiesPow

/-! Uniform mass of a product of independent inputs sharing one output. -/
noncomputable section
namespace Diameter250.Faster.Independent.StarMass
open Diameter250.Faster.Independent.Core StarBase

/-- The power mean inequality for a finitely supported law. -/
theorem ex_pow_le {Ω : Type*} (μ : Law Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (m : ℕ) :
    μ.ex f ^ m ≤ μ.ex (fun x => f x ^ m) := by
  rw [μ.ex_eq_sum_support, μ.ex_eq_sum_support]
  exact Real.pow_arith_mean_le_arith_mean_pow μ.support μ.mass f
    (fun x _ => μ.mass_nonneg x) μ.sum_support_mass (fun x _ => hf x) m

variable {P : Type} {n : ℕ} [NeZero n] (I : Type) [Fintype I]

theorem J_nonneg {F : Arr P n} (hF : ∀ z a, 0 ≤ F z a) (x : I → Input P n) :
    0 ≤ J I F x :=
  (unif (Fin n)).ex_nonneg (fun a => ∏ i, F (x i) a)
    fun a => Finset.prod_nonneg fun i _ => hF (x i) a

variable [Fintype P]

/-- Averaging the inputs first leaves the power of the column mean. -/
theorem J_exact (F : Arr P n) :
    (unif (I → Input P n)).ex (J I F) =
      (unif (Fin n)).ex (fun a => ((unif (Input P n)).ex fun z => F z a) ^ Fintype.card I) := by
  calc
    _ = (unif (Fin n)).ex (fun a =>
        (unif (I → Input P n)).ex fun x => ∏ i, F (x i) a) :=
      Law.ex_comm _ _ (fun (x : I → Input P n) a => ∏ i, F (x i) a)
    _ = _ := Law.ex_congr _ fun a => StarProd.unif_pow I (fun z => F z a)

theorem J_mass {F : Arr P n} (hF : ∀ z a, 0 ≤ F z a) :
    avgF F ^ Fintype.card I ≤ (unif (I → Input P n)).ex (J I F) := by
  rw [J_exact, avgF, Law.ex_comm _ _ F]
  exact ex_pow_le _ (fun a => (unif (Input P n)).ex fun z => F z a)
    (fun a => Law.ex_nonneg _ _ fun z => hF z a) _


end Diameter250.Faster.Independent.StarMass
end
