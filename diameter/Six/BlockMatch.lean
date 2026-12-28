import Six.BlockFibres
import Six.BlockFactorial
import Shared.Probability.Uniform
import Mathlib.Data.Fin.Rev

/-! The matching law of paper.tex 1641–1656, including the empty matching. -/

namespace Six.BlockFactorial

open Equiv Six.BlockFibres

/-- Reversing an even ordered set supplies a perfect matching. -/
theorem matching_exists {l : ℕ} (hl : Even l) :
    ∃ τ : Perm (Fin l), τ^2 = 1 ∧ ∀ i, τ i ≠ i := by
  refine ⟨Fin.revPerm, ?_, ?_⟩
  · rw [pow_two]
    apply Equiv.ext
    intro i
    exact Fin.rev_rev i
  · intro i hi
    obtain ⟨k, hk⟩ := hl
    have he : i.rev.val = i.val := congrArg Fin.val hi
    rw [Fin.val_rev] at he
    omega

theorem match_mem_iff {l : ℕ} (hl : Even l) {τ : Perm (Fin l)} :
    τ ∈ (matchLaw l).support ↔ τ^2 = 1 ∧ ∀ i, τ i ≠ i := by
  rw [matchLaw, Law.mem_support_cond (pr_unif_pos (matching_exists hl))]
  exact and_iff_right (mem_support_unif τ)

theorem match_mem {l : ℕ} (hl : Even l) {τ : Perm (Fin l)}
    (hτ : τ ∈ (matchLaw l).support) : τ^2 = 1 ∧ ∀ i, τ i ≠ i :=
  (match_mem_iff hl).mp hτ

end Six.BlockFactorial
