import Six.WalkCondition
import Six.WalkEntropy

/-! ## Action kernels
The fresh and preceding words in paper.tex lines 1819–1829 act on a finite
space X. In the application, X is the set of injective tuples. -/

noncomputable section
namespace Six.WalkKernel

open Finset Real Six.WalkCondition Six.WalkEntropy

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
  [DecidableEq X]

/-- An expectation against the transition row is an expectation over words. -/
theorem row_expectation (μ : G → ℝ) (x : X) (f : X → ℝ) :
    (∑ y, row μ x y * f y) = ∑ g, μ g * f (g • x) := by
  simp only [row, sum_mul]
  rw [sum_comm]
  simp

theorem row_law {μ : G → ℝ} (hμ : IsLaw μ) (x : X) : IsLaw (row μ x) := by
  refine ⟨fun y => sum_nonneg fun g _ => mul_nonneg (hμ.1 g) ?_, ?_⟩
  · split <;> norm_num
  · simpa [hμ.2] using row_expectation μ x (fun _ => 1)

/-- Multiply the two row-stochastic kernels in the order of action. -/
theorem row_mix (w μ : G → ℝ) (x y : X) :
    row (mix w μ) x y = ∑ v, row μ x v * row w v y := by
  rw [WalkCondition.row_mix, row_expectation μ x (fun v => row w v y)]
  simp only [row, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => sum_congr rfl fun u _ => ?_
  have e : (u • (g • x) = y) ↔ (g • x = u⁻¹ • y) := smul_eq_iff_eq_inv_smul u
  simp only [e]
  rw [mul_left_comm]

/-- Trace control gives the conditional entropy estimate for this action. -/
theorem entropy_from_trace {μ : G → ℝ} {p : X → ℝ}
    (hμ : IsLaw μ) (hp : IsLaw p) (htrace : fixedTrace X (gram μ) ≤ 3 / 2) :
    H p - log (3 / 2) ≤ ∑ x, p x * H (row μ x) := by
  rw [trace_gram] at htrace
  exact weighted_row_bound hp.1 hp.2 (fun x => (row_law hμ x).1)
    (fun x => (row_law hμ x).2) (by norm_num) htrace

section Identity

variable (G) [DecidableEq G]

/-- The empty word as a distribution on G. -/
def oneLaw (g : G) : ℝ := if g = 1 then 1 else 0

theorem oneLaw_law : IsLaw (oneLaw G) := by
  refine ⟨fun g => ?_, ?_⟩
  · unfold oneLaw
    split <;> norm_num
  · simp [oneLaw]

omit [Fintype X] in
theorem row_one (x y : X) :
    row (oneLaw G) x y = if x = y then 1 else 0 := by
  simp only [row, oneLaw, ite_mul, one_mul, zero_mul]
  simp

end Identity

end Six.WalkKernel
