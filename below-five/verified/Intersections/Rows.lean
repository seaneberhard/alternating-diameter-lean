import Intersections.Test

/-!
# Four restarts

The exponents in the first coordinate fall from 1.072 to 0.311.
All applications take place at the original vector.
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

def Run (n : ℕ) (C η s t : ℝ) :=
  ∀ {k : ℕ} {W : Set (A n)} {ξ : SumSpace (A n) k},
    Subgroup.closure W = ⊤ → BatchCost.Initial W ξ → Result (motion ξ) C η s t

theorem repeat_run {C η s t σ τ : ℝ} (earlier : ∀ᶠ n : ℕ in atTop, Run n C η s t)
    (start : ∀ᶠ n : ℕ in atTop, Step n s δ)
    (low : 0.042 ≤ s) (small : η ≤ 0.0005)
    (plan : Allowed (η/2) β σ τ) (good : γ + δ ≤ 0.4645)
    (sol : 0.533 ≤ β+γ) (cap : β+0.533 ≤ 0.999) :
    ∀ᶠ n : ℕ in atTop, Run n (C+10012) (η/2) σ τ := by
  filter_upwards [earlier,iterate start low small plan good sol cap C] with n old again
  intro k W ξ gen init
  exact again gen init.1 init.2.1 (old gen init)

theorem one (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, Run n (10012+10012) (0.0005/2) 0.751 1.092 := by
  have start : ∀ᶠ n : ℕ in atTop, Run n 10012 0.0005 1.072 1.092 :=
    by filter_upwards with n; intro k W ξ _ initial; exact initial.2.2.2
  have light : ∀ᶠ n : ℕ in atTop, Step n 1.072 0.304 := Families.first series
  exact repeat_run (β:=0.3725) (γ:=0.1605) start light (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem two (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, Run n (10012+10012+10012) (0.0005/2/2) 0.481 1.092 := by
  have light : ∀ᶠ n : ℕ in atTop, Step n 0.751 0.169 :=
    mid series (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact repeat_run (β:=0.2375) (γ:=0.2955) (one series) light (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem three (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, Run n (10012+10012+10012+10012) (0.0005/2/2/2) 0.3645 1.092 := by
  have light : ∀ᶠ n : ℕ in atTop, Step n 0.481 0.1112 :=
    mid series (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact repeat_run (β:=0.1797) (γ:=0.3533) (two series) light (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem four (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, Run n 50060 0.00003125 0.311 1.092 := by
  have light : ∀ᶠ n : ℕ in atTop, Step n 0.3645 0.084 :=
    wide series (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (50060:ℝ)=10012+10012+10012+10012+10012 by norm_num,
      show (0.00003125:ℝ)=0.0005/2/2/2/2 by norm_num]
  exact repeat_run (β:=0.1525) (γ:=0.3805) (three series) light (by norm_num) (by norm_num)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms one
#print axioms four
end Intersections
end
