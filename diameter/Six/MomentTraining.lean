import Six.MomentCheap
import Improved.Scale

/-!
# Finite batch parameters for a row of the final training table

See paper lines 783–795 and 3030–3040. The cost includes one dummy
record in addition to the exact second tuple and the retained records.
-/
noncomputable section
open Real Finset
namespace Six.MomentTraining

def C₁ : ℝ := 10^120

def lower (n f i j : ℕ) := MomentTrace.base n f i j / (2 * C₁ * C₁^i)

def upper (n f i j : ℕ) := 2 * MomentTrace.base n f i j

def width (n : ℕ) (c p out : ℝ) := (n:ℝ)^(2*CostTrainRow.alpha c p out + 0.000005)

def cost (n k j card : ℕ) (c p : ℝ) :=
  (card:ℝ) * (n:ℝ)^(-(c-p)*(k:ℝ)) * (n.descFactorial j : ℝ) + 1

theorem width_pow (n i : ℕ) (c p out : ℝ) :
    width n c p out ^ i = (n:ℝ)^((2*CostTrainRow.alpha c p out + 0.000005)*(i:ℝ)) :=
  (Real.rpow_mul_natCast (Nat.cast_nonneg n) _ i).symm

end Six.MomentTraining
end
