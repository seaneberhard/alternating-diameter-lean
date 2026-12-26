import Faster.Account
import Improved.Main

/-! Apply the certified growth estimate to all degrees and all generating sets. -/
namespace Diameter250.Faster

theorem diameter_fast : RealBound (1195/100) :=
  from_growth_fast Later.rich_eventually

theorem words_fast :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ (w.length : ℝ) ≤ (C:ℝ) * (n:ℝ)^(1195/100:ℝ) ∧ w.prod = g := by
  obtain ⟨C, h⟩ := diameter_fast
  exact ⟨C, fun n S hS => (h n S hS).2⟩

#check words_fast
#print axioms diameter_fast
#print axioms words_fast
end Diameter250.Faster
