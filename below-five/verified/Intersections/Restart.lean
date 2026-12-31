import Intersections.Weight

/-!
# Restarting the first-failure argument with a smaller target
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Intersections
variable {n k : ℕ} {p β δ γ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W U : Set (A n)} {a b : A n} {ξ : SumSpace (A n) k}
local notation "O" => Ten.LocalBreak.orbit

variable {σ τ η C : ℝ}

theorem restart (plan : Allowed η β σ τ) (good : γ + δ ≤ 0.4645)
    (sol : 0.533 ≤ β+γ) (cap : β+0.533 ≤ 0.999) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
        {a b : A n} {X : Finset (Fin n)},
      Subgroup.closure W = ⊤ → ShortCycles.Remaining W ξ → Vacancy.Uniform (motion ξ) factor →
      Pair U a b → Families.Light U a b δ →
      (X.card:ℝ) ≤ C*scale n → moves (motion ξ) ((n:ℝ)^η) X ⊆ U →
      Result (motion ξ) (C+10012) η σ τ := by
  filter_upwards [many good cap,BatchCost.blocks plan C,sizes] with n count run s
  intro k W U ξ a b X gen bad split pair light bound inside
  obtain ⟨i,high,cost⟩ := logarithmic s
  let chart := Intersections.chart (normal U a) (normal U b) pair.commute (target n γ) i (e n) high cost
  exact run gen bad split chart (inside.trans Subgroup.subset_closure) bound
    (count pair light) (degree _ _ _) (enough sol s.one chart.separate)

def Step (n : ℕ) (σ δ : ℝ) :=
  ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k},
    ShortCycles.Remaining W ξ → (∀ u ∈ U, u⁻¹ ∈ U) →
    (∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
    ∀ a b, Pair U a b → (motion ξ).dist a ≤ (n:ℝ)^σ → Families.Light U a b δ

theorem iterate {s : ℝ} (start : ∀ᶠ n : ℕ in atTop, Step n s δ)
    (low : 0.042 ≤ s) (small : η ≤ 0.0005)
    (plan : Allowed (η/2) β σ τ) (good : γ + δ ≤ 0.4645)
    (sol : 0.533 ≤ β+γ) (cap : β+0.533 ≤ 0.999) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {t : ℝ} {W : Set (A n)} {ξ : SumSpace (A n) k},
      Subgroup.closure W = ⊤ → ShortCycles.Remaining W ξ → Vacancy.Uniform (motion ξ) factor →
      Result (motion ξ) C η s t →
      Result (motion ξ) (C+10012) (η/2) σ τ := by
  filter_upwards [start,restart plan good sol cap C,sizes] with n step again h
  rintro k t W ξ gen bad split ⟨X,U,a,b,price,inside,sub,symm,_,fail⟩
  have cheap : ∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ) :=
    fun _ m => (sub m).1.trans (rpow_le_rpow_of_exponent_le h.one small)
  have short : (motion ξ).dist a ≤ (n:ℝ)^s := fail.short.elim (fun t => t.1)
    (fun t => t.1.trans (rpow_le_rpow_of_exponent_le h.one low))
  have light := step bad symm cheap _ _ fail.orbits short
  exact again gen bad split fail.orbits light price inside

#print axioms restart
#print axioms iterate
end Intersections
end
