import Amplify.Limit

/-!
# Growth inside the first normal closure after pinning
-/
open Finset Equiv Real Filter WeightedTree Copies Ten.LocalBreak
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace Amplify
variable {n k m : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k} {d : Gauge (A n)}

open NoAbelian

theorem ceiling (tight : Tight d H) (hn : 1 ≤ n) {S : Finset H}
    (fast : Fast S d 0.312) : SeriesCost.Ceiling S n := by
  intro g hg
  have b := (fast.rate hn hg).trans (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num : (0.312:ℝ)+0.20 ≤ 0.55))
  rw [←Subgroup.orderOf_coe g,SeriesCost.period]
  exact (tight g.val g.property b).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem plenty (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (A n)} {d : Gauge (A n)}, Incidences.Sparse d →
      Incidences.Excludes d H → Marking H d 0.312 → Tight d H → Plenty H d 0.312 := by
  filter_upwards [SeriesCost.alternative series,not_full,radii,
    subpower (by norm_num : (0:ℝ) < 0.0005),eventually_ge_atTop 1] with n alt no u v hn
  intro H d sp e marking tight
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨S,gen,fast⟩ := marking.gens
  rcases alt S gen (ceiling tight hn fast) with wealth|full
  · have bound : ShortNormal.lower n ≤ num n 0.9999 := by
      rw [ShortNormal.lower,num,exp_le_exp]
      linarith only [rpow_nonneg (log_nonneg one) (0.9999:ℝ)]
    exact abundance hn u.1 (u.2.trans (bound.trans v)) fast wealth
  exfalso
  apply no sp e marking.big
  intro g hg
  exact (fast.rate hn (full ⟨g,hg⟩)).trans (rpow_le_rpow_of_exponent_le one (by norm_num))

structure Ready (d : Gauge (A n)) (H : Subgroup (A n)) : Prop where
  excludes : Incidences.Excludes d H
  stock : Plenty H d 0.312

theorem prepare (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
      {a b : A n} {X : Finset (Fin n)}, ShortCycles.Remaining W ξ →
      Restrictions (motion ξ) X U a b → Ready (motion ξ) (span U a) := by
  filter_upwards [Incidences.limits,ClassWalk.allowance,InnerClass.marked,
    InnerClass.rich,plenty series] with n limits allow marked rich supply
  intro k W U ξ a b X bad out
  have m := marked bad out.toOutput
  have e := Incidences.main limits allow (show Incidences.Sparse (motion ξ) from bad.tests.close)
    out.fail.orbits m (rich bad out)
  refine ⟨e,supply bad.tests.close e ?_ out.first⟩
  obtain ⟨T,_,_,eq,c⟩ := m
  exact Copies.mark (full_size out.fail.orbits.first) eq.symm c

#print axioms prepare
end Amplify
end
