import Five

/-! Squared-distance sampling for the coding argument of smaller-balls.
The coordinates have total counting-measure energy one. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.CodeDensity

variable {Ω J : Type*} [Fintype Ω] [Fintype J] (F : J → Ω → ℝ)

/-- Probability of the ordered pair, relative to counting measure. -/
def pairWeight (p : Ω × Ω) : ℝ :=
  (∑ j, (F j p.1 - F j p.2) ^ 2) / (2 * (Fintype.card Ω : ℝ))

theorem pairWeight_nonneg (p : Ω × Ω) : 0 ≤ pairWeight F p :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem pairWeight_swap (p : Ω × Ω) : pairWeight F p.swap = pairWeight F p := by
  unfold pairWeight
  apply congrArg (fun x : ℝ => x / (2 * (Fintype.card Ω : ℝ)))
  exact sum_congr rfl fun j _ => by dsimp; ring

theorem centered_pair_sum (f : Ω → ℝ) (hf : Babai.centered f) :
    ∑ p : Ω × Ω, (f p.1 - f p.2) ^ 2 =
      2 * (Fintype.card Ω : ℝ) * Babai.energy f := by
  unfold Babai.centered at hf
  unfold Babai.energy
  rw [Fintype.sum_prod_type]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf,
    mul_zero, sub_zero, sum_const, card_univ, nsmul_eq_mul]
  ring

variable [Nonempty Ω]

theorem sum_pairWeight (hzero : ∀ j, Babai.centered (F j))
    (hnorm : ∑ j, Babai.energy (F j) = 1) :
    ∑ p, pairWeight F p = 1 := by
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold pairWeight
  rw [← sum_div, sum_comm]
  have h (j : J) := centered_pair_sum (F j) (hzero j)
  simp_rw [h]
  rw [← mul_sum, hnorm, mul_one, div_self (by positivity)]

theorem sum_sum_pairWeight (hzero : ∀ j, Babai.centered (F j))
    (hnorm : ∑ j, Babai.energy (F j) = 1) :
    ∑ z, ∑ w, pairWeight F (z, w) = 1 := by
  simpa only [Fintype.sum_prod_type] using sum_pairWeight F hzero hnorm

def pairLaw (hzero : ∀ j, Babai.centered (F j))
    (hnorm : ∑ j, Babai.energy (F j) = 1) : Law (Ω × Ω) :=
  Law.ofFinset univ (pairWeight F)
    (fun p _ => pairWeight_nonneg F p) (sum_pairWeight F hzero hnorm)

theorem pairLaw_ex (hzero : ∀ j, Babai.centered (F j))
    (hnorm : ∑ j, Babai.energy (F j) = 1) (f : Ω × Ω → ℝ) :
    (pairLaw F hzero hnorm).ex f = ∑ p, pairWeight F p * f p := rfl

theorem pairLaw_mass (hzero : ∀ j, Babai.centered (F j))
    (hnorm : ∑ j, Babai.energy (F j) = 1) (p : Ω × Ω) :
    (pairLaw F hzero hnorm).mass p = pairWeight F p := by
  classical
  rw [pairLaw, Law.mass_ofFinset, if_pos (mem_univ _)]

theorem pairLaw_symm (hzero : ∀ j, Babai.centered (F j))
    (hnorm : ∑ j, Babai.energy (F j) = 1) (f : Ω × Ω → ℝ) :
    (pairLaw F hzero hnorm).ex (fun p => f p.swap) = (pairLaw F hzero hnorm).ex f := by
  rw [pairLaw_ex, pairLaw_ex]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.prodComm Ω Ω) (fun p => pairWeight F p * f p))
  refine sum_congr rfl fun p _ => ?_
  change pairWeight F p * f p.swap = pairWeight F p.swap * f p.swap
  rw [pairWeight_swap]

end Diameter250.Faster.Independent.CodeDensity
end
