import OpenCore

/-! Product expectations on the independent copies in the star construction. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.StarProd
variable {I Z : Type*}

theorem iid_prod [Fintype I] (μ : Law Z) (f : I → Z → ℝ) :
    ((μ.iid I).ex fun x => ∏ i, f i (x i)) = ∏ i, μ.ex (f i) :=
  Law.ex_pi_prod (fun _ : I => μ) f

theorem iid_prod_finset [Finite I] (μ : Law Z) (S : Finset I) (f : I → Z → ℝ) :
    ((μ.iid I).ex fun x => ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, μ.ex (f i) :=
  Law.ex_pi_prod_finset (fun _ : I => μ) S f

theorem iid_pow (I : Type*) [Fintype I] (μ : Law Z) (f : Z → ℝ) :
    ((μ.iid I).ex fun x => ∏ i, f (x i)) = μ.ex f ^ Fintype.card I := by
  simpa only [prod_const, card_univ] using iid_prod μ (fun _ : I => f)

variable [Finite Z] [Nonempty Z]

theorem unif_prod [Fintype I] (f : I → Z → ℝ) :
    ((unif (I → Z)).ex fun x => ∏ i, f i (x i)) = ∏ i, (unif Z).ex (f i) := by
  rw [unif_fun I Z, iid_prod]

theorem unif_prod_finset [Finite I] (S : Finset I) (f : I → Z → ℝ) :
    ((unif (I → Z)).ex fun x => ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, (unif Z).ex (f i) := by
  rw [unif_fun I Z, iid_prod_finset]

theorem unif_pow (I : Type*) [Fintype I] (f : Z → ℝ) :
    ((unif (I → Z)).ex fun x => ∏ i, f (x i)) = (unif Z).ex f ^ Fintype.card I := by
  rw [unif_fun I Z, iid_pow]

end Diameter250.Faster.Independent.StarProd
end
