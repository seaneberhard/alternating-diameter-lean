import CodeProcess
import CodeStep
import PowerConv

/-! The mismatch count records decoding errors without changing the product law. -/

noncomputable section
namespace Diameter250.Faster.Independent.CodeMarginal
open PowerBase

variable {G Ω : Type*} [Group G]
  (p : Law (Ω × Ω)) (h : Ω → Ω → G) (guess : G → Ω × Ω → Bool)

/-- Each recursive step appends an independent increment on the right. -/
theorem marginal (k : ℕ) (f : G → ℝ) :
    (CodeProcess.run p h guess k).ex (fun x => f x.1) = (walk (CodeStep.ζ p h) k).ex f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [CodeProcess.run_succ_ex, PowerConv.walk_succ_right, conv_ex, ← ih]
    refine Law.ex_congr _ fun x => ?_
    simp only [CodeStep.ζ_ex, mul_one]

/-- Forgetting the mismatch count gives the original random walk. -/
theorem map_fst (k : ℕ) :
    (CodeProcess.run p h guess k).map Prod.fst = walk (CodeStep.ζ p h) k :=
  Law.ext' (marginal p h guess k)

end Diameter250.Faster.Independent.CodeMarginal
