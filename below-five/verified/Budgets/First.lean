import Budgets.Run

/-!
# The unconditional first failure given the two growth inputs

A single vector works for the symmetric and asymmetric tests,
although the resulting alphabets and pairs need not agree.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual ShortNormal FromSeed WeightedTree Pinned
open scoped Classical
noncomputable section
namespace BatchCost
variable {n : ℕ} {δ β σ C : ℝ}

variable {k : ℕ} {S : Set (A n)} {ξ : SumSpace (A n) k} {τ : ℝ}

theorem start (h : Allowed δ 0.533 σ τ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {S : Set (A n)} {ξ : SumSpace (A n) k},
      Subgroup.closure S = ⊤ → ShortCycles.Remaining S ξ → Vacancy.Uniform (motion ξ) factor →
      Result (motion ξ) 10012 δ σ τ := by
  filter_upwards [h.ready,place 0] with n s room
  intro k S ξ gen bad all
  have fit : 10008*log (n:ℝ)^2 ≤ (a n:ℝ)*q n := by
    unfold Place at room
    linarith only [s.square,room]
  have b : target n 0.533 ≤ n := by
    refine Nat.ceil_le.mpr ?_
    exact (rpow_le_rpow_of_exponent_le s.one (by norm_num : (0.533:ℝ) ≤ 1)).trans_eq
      (rpow_one _)
  exact grow (by change 10008*log (n:ℝ)^2+2*depth n*Vacancy.width n ≤ 10012*scale n
                 linarith only [s.square,s.extra])
    ((build h s).singleton gen bad all fit s.base.1 b (Nat.le_ceil _))

def Initial (S : Set (A n)) (ξ : SumSpace (A n) k) :=
  ShortCycles.Remaining S ξ ∧ Vacancy.Uniform (motion ξ) factor ∧
    Result (motion ξ) 10012 0.0005 1.072 1.072 ∧
    Result (motion ξ) 10012 0.0005 1.072 1.092

theorem initial (growth : WordGrowth) (strong : StrongGrowth) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley S).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, Initial S ξ := by
  have first : Allowed 0.0005 0.533 1.072 1.072 := by constructor <;> norm_num
  have extra : Allowed 0.0005 0.533 1.072 1.092 := by constructor <;> norm_num
  filter_upwards [Vacancy.situated growth strong factor,start first,start extra] with n given a b
  intro S gen large
  obtain ⟨k,ξ,bad,all⟩ := given S gen large
  exact ⟨k,ξ,bad,all,a gen bad all,b gen bad all⟩

#print axioms start
#print axioms initial
end BatchCost
end
