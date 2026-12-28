import Six.NestTailSingle
import Six.OrbitSlack
import Six.OrbitTailSum

/-! The single-continuation estimate at all depths of the ordinary
routing tree, paper.tex lines 966–977. -/
noncomputable section
open Equiv Finset Classical Babai.Alt Diameter250
namespace Six.OrbitTailOne

open NestChain NestKernel OrbitExpose OrbitExposeTail OrbitTail OrbitFreshPath
open OrbitTailSplit (tail TailOK)
open NestSigned (steps)

variable {n j e : ℕ}

theorem single (hn : Tall n) (he : (2:ℝ)^e ≤ (n:ℝ)^(0.01595:ℝ))
    (h : Perm (Fin n)) (hs : NestSquare.fixed (h^2) < (n:ℝ)^(0.804:ℝ)) :
    ∀ j < e, ∀ x a,
      (1 - (n:ℝ)^(-0.18:ℝ)/1000) * uniform (fun g => goodRaw h g j x) ≤
        uniform (pairEvent h j x a a) := by
  intro j hj x a
  obtain ⟨bound,small,_⟩ := OrbitSlack.slack hn he hj a h hs
  apply OrbitTailSum.single
  intro P U z g hp hc
  have hz : z ∉ Set.range P := hc.2 ▸ fork_new hp
  have eq : forkCell h P U z = fun g' => cell P P U g' ∧
      (if axis j true then g'.2 else g'.1) z = h⁻¹ (centre j U (index j)) := by
    funext g'
    exact propext (fork_cell_iff hp hc.1 z g')
  have le : size j + 2*(tail j a).length + 10 ≤ n := by
    unfold tail
    omega
  rw [eq]
  have price := NestTailSingle.price h P U z (h⁻¹ (centre j U (index j))) hz
    (axis j true) (tail j a) (after_fork_alternates j a) le
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left small _) (OrbitSwap.nn _)) price

end Six.OrbitTailOne
#print axioms Six.OrbitTailOne.single
