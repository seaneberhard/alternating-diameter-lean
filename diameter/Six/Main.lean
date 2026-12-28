import Six.Endgame
import Six.NestTailFinish
import Six.LateBranch

/-!
# Theorem 12. The diameter of alternating groups

For every n and every generating set S of Aₙ there is a word of length at
most C n^(622/100) for every element, with letters in S or their inverses.
The same absolute C bounds the diameter of the undirected Cayley graph.
-/

open Filter
namespace Six

theorem opening_tests : ∀ᶠ n : ℕ in atTop, OrbitFresh.Tests n := by
  filter_upwards [Diameter250.eventually_tall] with n hn
  exact NestTailFinish.tests hn

end Six

namespace Diameter250.Faster

theorem diameter_622 : RealBound (622/100) := by
  rw [show (622:ℝ)/100 = 6.22 by norm_num]
  exact Six.Endgame.finish Six.opening_tests Six.LateBranch.sharp

theorem alternating_diameter_622 :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (C:ℝ) * (n:ℝ)^(622/100:ℝ) ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧
          (w.length : ℝ) ≤ (C:ℝ) * (n:ℝ)^(622/100:ℝ) ∧ w.prod = g :=
  diameter_622

theorem words_622 :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧
          (w.length : ℝ) ≤ (C:ℝ) * (n:ℝ)^(622/100:ℝ) ∧ w.prod = g := by
  obtain ⟨C,h⟩ := diameter_622
  exact ⟨C,fun n S gen => (h n S gen).2⟩

end Diameter250.Faster
#print axioms Diameter250.Faster.diameter_622
#print axioms Diameter250.Faster.alternating_diameter_622
#print axioms Diameter250.Faster.words_622
