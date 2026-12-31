import Intersections.Rows

/-!
# A more restrictive necessary condition for large diameter

The same vector gives the cycle tests, the inner and outer volume
tests and one of these two short pairs. The alphabet and pair are
the ones from the fourth restart.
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

def Choice (d : Gauge (A n)) (U : Set (A n)) (a b : A n) :=
  (d.dist a ≤ (n:ℝ)^(0.311:ℝ) ∧ d.dist b ≤ (n:ℝ)^(0.311:ℝ) ∧
    Families.Light U a b 0.084 ∧ Families.Light U b a 0.084) ∨
  (d.dist a ≤ (n:ℝ)^(0.042:ℝ) ∧ d.dist b ≤ (n:ℝ)^(1.092:ℝ) ∧
    Families.Light U a b 0.068)

structure Output (d : Gauge (A n)) (X : Finset (Fin n)) (U : Set (A n))
    (a b : A n) : Prop where
  price : (X.card:ℝ) ≤ 50060*scale n
  inside : moves d ((n:ℝ)^(0.000015625:ℝ)) X ⊆ U
  outside : U ⊆ moves d ((n:ℝ)^(0.00003125:ℝ)) X
  reverse : ∀ g ∈ U, g⁻¹ ∈ U
  size : num n 3.998 ≤ (Fintype.card U:ℝ)
  fail : Failure U d ((n:ℝ)^(0.042:ℝ)) ((n:ℝ)^(0.311:ℝ)) ((n:ℝ)^(1.092:ℝ)) a b
  choice : Choice d U a b

theorem obtain_pair (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W : Set (A n)} {ξ : SumSpace (A n) k},
      Subgroup.closure W = ⊤ → BatchCost.Initial W ξ →
      ∃ X U a b, Output (motion ξ) X U a b := by
  have step : ∀ᶠ n : ℕ in atTop, Step n 0.311 0.084 :=
    wide series (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [four series,step,short series,sizes] with n run both left h
  intro k W ξ gen init
  obtain ⟨X,U,a,b,price,inside,sub,symm,size,fail⟩ := run gen init
  rw [show (0.00003125:ℝ)/2=0.000015625 by norm_num] at inside
  have cheap : ∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ) :=
    fun _ m => (sub m).1.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))
  refine ⟨X,U,a,b,price,inside,sub,symm,size,fail,?_⟩
  have swapped : Pair U b a :=
    ⟨fun _ i _ j => (fail.orbits.commute _ j _ i).symm,fail.orbits.second,fail.orbits.first⟩
  rcases fail.short with s | s
  · exact .inl ⟨s.1,s.2,both init.1 symm cheap _ _ fail.orbits s.1,
      both init.1 symm cheap _ _ swapped s.2⟩
  exact .inr ⟨s.1,s.2,left init.1 symm cheap _ _ fail.orbits s.1⟩

theorem required (growth : WordGrowth) (strong : StrongGrowth) (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ W : Set (A n), Subgroup.closure W = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley W).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, BatchCost.Initial W ξ ∧
        ∃ X U a b, Output (motion ξ) X U a b := by
  filter_upwards [BatchCost.initial growth strong,obtain_pair series] with n start finish
  intro W gen big
  obtain ⟨k,ξ,init⟩ := start W gen big
  exact ⟨k,ξ,init,finish gen init⟩

#print axioms obtain_pair
#print axioms required
end Intersections
end
