import Reduction.ReadArrowConditional
import Reduction.ReadArrowMass
import Reduction.DirectJoint

/-! Proposition 10.1. At fixed auxiliary permutations, test the precise
joint event by summing the disjoint fibres of the inverse prefix. Then
average the reciprocal size of the record fibre. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Classical Direct

variable {n k i j q : ℕ} {S C : Finset (A n)} {r : ℝ} {ν : Law C}
  {u : Tuples n q → ℝ}

/-- This summation retains the exact event probability even for empty
cells. No division by the probability of a prescribed prefix is needed. -/
theorem sum_prefix (ν : Law C) (P : Tuples n (i+j)) (F : Finset (Fin n))
    (t : A n × A n) (g : A n → ℝ) (a : ℝ)
    (cells : ∀ R : Tuples n (i+j),
      ν.mean (fun v => bit (v • R = P) * g v) ≤ ν.prob (fun v => v • R = P) * a) :
    ν.mean (fun v => bit (jointEvent P F t v) * g v) ≤ ν.prob (jointEvent P F t) * a := by
  let L := univ.filter fun R : Tuples n (i+j) =>
    inside (cut i j R).1 (movedSet t.1 F) ∧ inside (cut i j R).2 (movedSet t.2 F)
  have part (v : A n) :
      bit (jointEvent P F t v) = ∑ R ∈ L, bit (v • R = P) := by
    have mem : v⁻¹ • P ∈ L ↔ jointEvent P F t v := by
      simp only [L, mem_filter, mem_univ, true_and]
      rfl
    have eq (R : Tuples n (i+j)) : (v • R = P) = (R = v⁻¹ • P) :=
      propext eq_inv_smul_iff.symm
    simp_rw [eq]
    by_cases h : jointEvent P F t v
    · rw [bit_yes h, sum_eq_single_of_mem _ (mem.mpr h) (fun _ _ ne => bit_no ne), bit_yes rfl]
    rw [bit_no h]
    symm
    apply sum_eq_zero
    intro R hR
    exact bit_no (fun e => h (mem.mp (e ▸ hR)))
  unfold Law.prob
  simp_rw [part, sum_mul]
  rw [ν.linear_sum L (fun R v => bit (v • R = P) * g v),
    ν.linear_sum L (fun R v => bit (v • R = P)), sum_mul]
  exact sum_le_sum fun R _ => cells R


end Babai.Alt.Reading.Arrow
end
