import Copies.Sizes

/-!
# The repeated-action alternative in a first-failure pair

The implication is directional. It uses only the length of a and
does not refer to a bound on b. The same construction applies after
interchanging the two groups when the corresponding bound is available.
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

open BatchCost ShortNormal

structure Prepared (H K : Subgroup (A n)) (d : Gauge (A n))
    (p β δ : ℝ) (X : Finset (Fin n)) : Prop where
  sample : Sample H K (target n δ) (target n (β-δ)) ((n:ℝ)^β) X
  plenty : Plenty H d p
  order : ∀ g : H, d.dist g.val ≤ (n:ℝ)^(p+0.20) → (orderOf g:ℝ) ≤ SeriesCost.period n

theorem prepare (series : SeriesCost.Input.{0})
    (hp : 0.043 ≤ p) (top : p ≤ 1.093) (pos : 0 ≤ δ)
    (lt : δ ≤ β) (room : 2*β-δ < 0.999) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Remaining W ξ → (∀ u ∈ U, u⁻¹ ∈ U) →
      (∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
      Tests (motion ξ) p ((n:ℝ)^β) →
      ∀ a b, Pair U a b → (motion ξ).dist a ≤ (n:ℝ)^(p-0.001) →
      (n:ℝ)^(0.999:ℝ) < ((heavy (span U a) (span U b) (target n δ)).card:ℝ) →
      ∃ X, Prepared (span U a) (span U b) (motion ξ) p β δ X := by
  filter_upwards [normal_marking hp top,select pos lt room,plenty series,
    eventually_ge_atTop 1] with n mark pick rich hn
  intro k W U ξ bad symm cost tests a b pair short many
  have u := mark bad symm cost a pair.first short
  obtain ⟨X,s⟩ := pick pair.commute pair.first.small many
  exact ⟨X,s,rich s tests u,fun _ h => s.short_order hn tests h⟩

theorem first_tests (hn : 1 ≤ (n:ℝ)) (bad : ShortCycles.Remaining W ξ) :
    Tests (motion ξ) 1.073 ((n:ℝ)^(0.57:ℝ)) := by
  constructor
  · intro g cost ne
    exact bad.laterTests.high g (cost.trans (rpow_le_rpow_of_exponent_le hn (by norm_num))) ne
  intro g cost noninv
  exact (bad.laterTests.noninv g (cost.trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
    noninv).trans_le (rpow_le_rpow_of_exponent_le hn (by norm_num))

theorem first (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Remaining W ξ → (∀ u ∈ U, u⁻¹ ∈ U) →
      (∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
      ∀ a b, Pair U a b → (motion ξ).dist a ≤ (n:ℝ)^(1.072:ℝ) →
      (n:ℝ)^(0.999:ℝ) < ((heavy (span U a) (span U b) (target n 0.304)).card:ℝ) →
      ∃ X, Prepared (span U a) (span U b) (motion ξ) 1.073 0.57 0.304 X := by
  filter_upwards [prepare (p:=1.073) (β:=0.57) (δ:=0.304) series
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop 1] with n good hn
  intro k W U ξ bad symm cost a b pair price
  exact good bad symm cost (first_tests (by exact_mod_cast hn) bad) a b pair
    (by rw [show (1.073:ℝ)-0.001=1.072 by norm_num]; exact price)

#print axioms prepare
#print axioms first
end Copies
end
