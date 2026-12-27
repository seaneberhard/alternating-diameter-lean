import Five

/-! A more economical last comparison for the smaller-ball theorem. -/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.FineStart
variable {n : ℕ}

def Start (S : Finset (A n)) : Prop :=
  ∃ (t m : ℕ) (a d : ℝ) (μ : Law (Perm (Fin n))),
    PastThreshold n t ∧ 8/100 ≤ a ∧ a*log (n:ℝ) ≤ log (t:ℝ) ∧
    0 ≤ d ∧ (m:ℝ) ≤ (n:ℝ)^d ∧
    2*2 + d + 2000002/1000000 * log (1/a) ≤ 8999997/1000000 ∧
    (∀ g ∈ μ.support, ∃ v ∈ ball S ((n:ℝ)^2), v.val = g) ∧
    collisions t (symmetrize μ ^ m) ≤ 2

end Diameter250.Faster.Independent.FineStart
end
