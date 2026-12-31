import Copies.Fibre
import Budgets.First

/-!
# A cheap marking for either normal closure at the first failure
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}
open Ten.Passage.Reduce Ten.Law Vtlean.NonVN
open Diameter250 Ten.Reload Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open FromSeed
variable {q : ℕ} {B p β δ σ : ℝ} {d : Gauge (A n)}
    {U W : Set (A n)} {ξ : SumSpace (A n) k}

open ShortNormal

theorem mark (h : ShortNormal.num n 2.9965 < (Nat.card H:ℝ))
    (gen : H = Subgroup.closure U) (cheap : ∀ g ∈ U, d.dist g ≤ (n:ℝ)^p) :
    Marking H d p := by
  subst H
  let S := (Subgroup.closure U).subtype ⁻¹' U
  refine ⟨h,S.toFinset,?_,fun g hg => cheap g.val (show g ∈ S from Set.mem_toFinset.mp hg)⟩
  rw [Set.coe_toFinset]
  exact Subgroup.closure_preimage_eq_top U

theorem full_size (h : Family U a) :
    num n 2.9965 < (Nat.card (span U a):ℝ) := by
  let Z := values U (signal a)
  have t : Z.card ≤ Nat.card (span U a) := by
    rw [← Fintype.card_coe Z,←Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective
      (fun x : Z => (⟨x.val,contained U a _ x.property⟩ : span U a))
      (fun _ _ eq => Subtype.ext (congrArg (fun t : span U a => t.val) eq))
  exact h.many.trans_le (Nat.cast_le.mpr t)

theorem normal_price (h : 0.043 ≤ p) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(p-0.001)+2*(steps n 0.037:ℝ)*(n:ℝ)^(0.0005:ℝ) ≤ (n:ℝ)^p := by
  filter_upwards [shiftPower (by norm_num : (0.0375:ℝ)<0.042) 6,
    shiftPower (show p-0.001 < p by linarith) 2,eventually_ge_atTop 1] with n low all hn
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have cap : 2*(steps n 0.037:ℝ)*(n:ℝ)^(0.0005:ℝ) ≤ (n:ℝ)^(p-0.001) := by
    calc
      _ ≤ 2*(3*(n:ℝ)^(0.037:ℝ))*(n:ℝ)^(0.0005:ℝ) := by
        have e := upperSteps np (by norm_num : (0:ℝ) ≤ 0.037)
        gcongr
      _ = 6*(n:ℝ)^(0.0375:ℝ) := by
        rw [show (0.0375:ℝ)=0.037+0.0005 by norm_num,rpow_add (zero_lt_one.trans_le np)]
        ring
      _ ≤ _ := low.trans (rpow_le_rpow_of_exponent_le np (by linarith))
  linarith only [cap,all]

theorem normal_marking (hp : 0.043 ≤ p) (cap : p ≤ 1.093) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Remaining W ξ → (∀ u ∈ U, u⁻¹ ∈ U) →
      (∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
      ∀ a, Family U a → (motion ξ).dist a ≤ (n:ℝ)^(p-0.001) →
        Marking (span U a) (motion ξ) p := by
  filter_upwards [normal_price hp,eventually_ge_atTop 1] with n price hn
  intro k W U ξ bad symm cheap a f c
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have seed : ∀ u ∈ ({a} : Set (A n)), (motion ξ).dist u ≤ (n:ℝ)^(p-0.001) := by
    rintro y (rfl : y=a)
    exact c
  have eq := bad.early U {a} symm
    (fun _ h => (seed _ h).trans (rpow_le_rpow_of_exponent_le np (by linarith only [cap])))
    (fun _ h => (cheap _ h).trans (rpow_le_rpow_of_exponent_le np (by norm_num)))
  exact mark (full_size f) eq (fun _ ha => (cost seed cheap (by positivity) _ _ ha).trans price)

#print axioms normal_marking
end Copies
end
