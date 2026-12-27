import WeightedLetters
import VariableRows

/-!
The weighted Haar estimate for the prefix argument in Section 4.
The diagonal probability is averaged over all u-sets, before the
prefix is specified. An upper bound on the atom masses yields one
sufficient estimate for this average.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Diameter250.Faster.Independent.WeightedLower
open RandomPrefix WeightedLetters

variable {n u : ℕ} {m : ℝ}

theorem lower_of_diagonal (b : Law (A n)) (hu : u ≤ n)
    (diag : avg (layer (Fin n) u) (fun U => (sample b U).pr (fun p => p.1 = p.2)) ≤ 1/6)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (P : Finset (Fin n)) (hp : P.card ≤ u) (x : Fin n) (hx : x ∉ P)
    (y : Fin n) (hy : y ∉ P) (ne : x ≠ y) :
    1 / (6 * (n:ℝ)) ≤ NestedTest.haar (sample b) (fun a => (relative a).val) u P x y := by
  refine resampled_lower (L := sample b) (Nest.above_ready hp hu) ?_ ?_ diag hx hy ne
  · exact fun U _ a ha => (WeightedLetters.support b U a ha).2.2
  · intro U _ a ha diff
    obtain ⟨h₁,h₂,_⟩ := WeightedLetters.support b U a ha
    have hm := moving a.1 h₁ a.2 h₂ diff
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5), mul_comm] at hm
    change n ≤ 5 * (a.2⁻¹ * a.1).val.support.card
    exact_mod_cast hm

theorem lower (b : Law (A n)) (hu : u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (P : Finset (Fin n)) (hp : P.card ≤ u) (x : Fin n) (hx : x ∉ P)
    (y : Fin n) (hy : y ∉ P) (ne : x ≠ y) :
    1 / (6 * (n:ℝ)) ≤ NestedTest.haar (sample b) (fun a => (relative a).val) u P x y := by
  refine lower_of_diagonal b hu ?_ moving P hp x hx y hy ne
  rw [as_law (Nest.layer_ready hu)]
  apply Babai.Law.cap
  intro U hU
  have h := (WeightedLetters.on_letters b m bound U).2.2.2
  rw [layer_mem.mp hU] at h
  exact h.trans matching

end Diameter250.Faster.Independent.WeightedLower
end
