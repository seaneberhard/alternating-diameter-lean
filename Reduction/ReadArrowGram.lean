import Reduction.Patterns

/-! Equation (10.2) and the diagonal contribution in Lemma 10.3.
The argument applies to any test function w, in particular after
relabelling by any permutation, and to any law on the fibre. -/

noncomputable section
open Finset
namespace Babai.Alt.Reading.Arrow

variable {n q : ℕ} {J : Finset (A n)}

/-- Expand the sum of squared entries using two independent draws. -/
private lemma two_draws (ρ : Law J) (Z : A n → Tuples n q → ℝ) :
    energy (gram ρ Z) = ρ.mean (fun x => ρ.mean (fun y => pairing (Z y) (Z x) ^ 2)) := by
  simp_rw [gram_pair]
  unfold pairing
  rw [ρ.linear_sum univ (fun z x => gram ρ Z z * squareVec (Z x) z)]
  unfold energy
  exact sum_congr rfl fun z _ => by rw [ρ.scale, sq]; rfl

/-- Reindex by the first draw. The quotient is y times the inverse of x. -/
theorem gram_relabel (ρ : Law J) (w : Tuples n q → ℝ) :
    energy (gram ρ (fun x z => w (x • z))) =
      ρ.mean (fun x => ρ.mean (fun y => (∑ z, w z * w ((y*x⁻¹).val • z))^2)) := by
  rw [two_draws]
  refine ρ.congr fun x _ => ρ.congr fun y _ => ?_
  change (∑ z, w (y • z) * w (x • z))^2 = (∑ z, w z * w ((y*x⁻¹) • z))^2
  apply congrArg (fun t : ℝ => t ^ 2)
  refine Fintype.sum_equiv (MulAction.toPerm x) _ _ fun z => ?_
  have rev : (y*x⁻¹) • (x • z) = y • z :=
    (mul_smul y x⁻¹ (x • z)).trans (congrArg (fun t : Tuples n q => y • t) (inv_smul_smul x z))
  exact (mul_comm (w (y • z)) (w (x • z))).trans
    (congrArg (fun t => w (x • z) * w t) rev.symm)

/-- Equation (10.2) in the notation of the Gram comparison. -/
theorem gram_identity (hj : J.Nonempty) (u : Tuples n q → ℝ) (v : A n) :
    energy (gram (Law.uniform hj) (shifted u v)) =
      (Law.uniform hj).mean (fun x => (Law.uniform hj).mean (fun y =>
        (∑ z, u (v • z) * u (v • ((y*x⁻¹).val • z)))^2)) := by
  have e : shifted u v = fun (x : A n) z => u (v • (x • z)) := by
    funext x z
    exact congrArg u (mul_smul v x z)
  rw [e]
  exact gram_relabel (Law.uniform hj) (fun z => u (v • z))

/-- Exact diagonal term. With counting norm one this equals one. -/
theorem gram_relabel_diag (w : Tuples n q → ℝ) {x y : A n} (eq : x = y) :
    (∑ z, w z * w ((y*x⁻¹).val • z))^2 = (energy w)^2 := by
  have act (z : Tuples n q) : (y*x⁻¹).val • z = z := by
    change (y*x⁻¹) • z = z
    rw [eq, mul_inv_cancel]
    exact one_smul (A n) z
  simp only [act, energy, sq]

theorem gram_diag {u : Tuples n q → ℝ} {x y : A n}
    (norm : energy u ≤ 1) (v : A n) (eq : x = y) :
    (∑ z, u (v • z) * u (v • ((y*x⁻¹).val • z)))^2 ≤ 1 := by
  rw [gram_relabel_diag (fun z => u (v • z)) eq]
  exact pow_le_one₀ (energy_nonneg _) ((energy_action u v).trans_le norm)

end Babai.Alt.Reading.Arrow
end

