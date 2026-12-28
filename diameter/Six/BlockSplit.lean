import Six.BlockPath
import Six.BlockFibres

/-!
# Admissible support lengths for the two matchings

The support union is exact, so replacing the original set by the support
discards precisely the singleton cycles. See paper.tex, lines 1640–1656.
-/

namespace Six.BlockSplit

open Equiv Equiv.Perm BlockFibres

theorem split {h : ℕ} (χ : Perm (Fin h)) (hb : 2 ≤ χ.numCycles) :
    ∃ α β : Perm (Fin h), χ = α⁻¹ * β ∧ α^2 = 1 ∧ β^2 = 1 ∧
      α.support ∪ β.support = χ.support ∧
      α.support.card + β.support.card = 2 * (h - χ.numCycles) ∧
      α.support.card ≤ β.support.card + 2 ∧ β.support.card ≤ α.support.card + 2 ∧
      admissible h χ.numCycles α.support.card ∧ admissible h χ.numCycles β.support.card := by
  obtain ⟨α, β, p, hα, hβ⟩ := balanced χ
  have hcycles := χ.numCycles_eq_card_cycleType_add
  rw [Fintype.card_fin] at hcycles
  have hcard := χ.support.card_le_univ
  rw [Fintype.card_fin] at hcard
  have htotal := p.total
  have hinv : α⁻¹ = α := inv_eq_of_mul_eq_one_right (by rw [← pow_two, p.left])
  refine ⟨α, β, by rw [hinv, p.prod], p.left, p.right, p.support_eq, by omega, by omega, hβ,
    ⟨?_, by omega, by omega⟩, ⟨?_, by omega, by omega⟩⟩
  · exact even_iff_two_dvd.mpr (two_dvd_card_support p.left)
  · exact even_iff_two_dvd.mpr (two_dvd_card_support p.right)

end Six.BlockSplit
