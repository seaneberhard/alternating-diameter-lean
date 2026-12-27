import FineMain

/-! A common bound for undirected diameter and word length. -/
namespace Diameter250.Faster

theorem diameter_sharper : RealBound (1076160/100000) :=
  Independent.FineMain.general

theorem words_sharper :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ (w.length : ℝ) ≤ (C:ℝ) * (n:ℝ)^(1076160/100000:ℝ) ∧
          w.prod = g := by
  obtain ⟨C, h⟩ := diameter_sharper
  exact ⟨C, fun n S hS => (h n S hS).2⟩

#print axioms diameter_sharper
#print axioms words_sharper

end Diameter250.Faster
