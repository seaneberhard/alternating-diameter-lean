import Six.Reduction
import Six.BlockMix

/-!
Passing from a symmetric law to a positive walk in the fixed-letter exit.
See paper.tex, lines 2460–2463 and 3198–3209. Squaring preserves mixing at
the same tuple size, and the same square works in both representations.
-/

namespace Six.RouteExitMix

open GroupDiameter Babai.Alt Six.OnAlt Six.TraceRegular

variable {n : ℕ}

theorem square_positive (a : Law (A n))
    (ha : ∀ f : A n → ℝ, a.ex (fun g => f g⁻¹) = a.ex f) :
    PositiveDefinite (extend (a ^ 2)) ∧ (K (a ^ 2).mass).PosSemidef := by
  have hinv : a.map (·⁻¹) = a := Law.ext' ha
  have hsq : a ^ 2 = symmetrize a := by rw [symmetrize, hinv, pow_two]
  rw [hsq, BlockMix.extend_symmetrize]
  exact ⟨positiveDefinite_symmetrize _, BlockMix.K_posSemidef (BlockMix.mass_symmetrize a)⟩

theorem square_mixes (a : Law (A n)) (j t : ℕ) (h : Mixes (extend (a ^ j)) t) :
    Mixes ((extend (a ^ 2)) ^ j) t := by
  rw [← extend_pow, ← pow_mul, two_mul, pow_add, extend_pow]
  exact h.mul_right _

end Six.RouteExitMix
