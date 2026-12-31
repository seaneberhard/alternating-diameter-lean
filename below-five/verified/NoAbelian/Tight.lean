import NoAbelian.Order

/-!
# The full order occurs as a period on short words
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit


def Tight (d : Gauge (A n)) (H : Subgroup (A n)) :=
  ∀ g ∈ H, d.dist g ≤ (n:ℝ)^(0.55:ℝ) → (orderOf g:ℝ) ≤ (n:ℝ)^(0.533:ℝ)

theorem tighten :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W : Set (A n)} {ξ : SumSpace (A n) k}
        {H : Subgroup (A n)},
      ShortCycles.Remaining W ξ → (∀ x, ((O H x).card:ℝ) < (n:ℝ)^(0.533:ℝ)) →
      SeePrime.Limited (motion ξ) H → Tight (motion ξ) H := by
  filter_upwards [BatchCost.sizes,Ten.Periods.uniformFactors (by norm_num : (0:ℝ)<0.01)
    (by norm_num : (0:ℝ)<1)] with n h divs
  intro k W ξ H bad small bound g mem price
  have one : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from lt_of_lt_of_le (by decide) h.hn)
  have top := divs (orderOf g) (by rw [rpow_one];exact Nat.cast_le.mpr (bound _ mem price))
  apply misses H g mem small (R:=(n:ℝ)^(0.533:ℝ)) _ (by positivity)
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right top (by positivity))
    rw [←rpow_add (by positivity)]
    simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt one
      (by norm_num : (0.01:ℝ)+0.533<1)
  intro i hi ne
  apply le_of_lt (bad.tests.close _ _ ne)
  apply le_trans (Ten.Centres.powGauge _ _ _)
  exact (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)).trans
    (loadFactor h.one (by norm_num) price)

#print axioms tighten
end NoAbelian
end
