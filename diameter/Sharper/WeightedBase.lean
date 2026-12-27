import VariableWalk

/-!
The kernel used in the weighted row argument. The first law is arbitrary.
Keeping the auxiliary draw outermost makes the prefix coupling explicit.
-/
noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical

namespace Diameter250.Faster.Independent.WeightedBase
open RandomPrefix Exceptional

variable {n : ℕ} {B : Finset (A n)}

def forward (b : Law (A n)) (μ : Babai.Law B) : Law (A n) :=
  (JointWords.words μ).bind fun v => b.map fun g => g * v

def trans (b : Law (A n)) (μ : Babai.Law B) (u : ℕ) : Kernel n :=
  NestedTest.actual
    (fun U => Resample.joint b (Resample.restrict (fun g : A n => g.val) U))
    (fun a => (relative a).val) μ u

def bad (b : Law (A n)) (μ : Babai.Law B) (u p : ℕ) : Finset (Tuples n p) :=
  univ.filter fun z => fails (trans b μ u) (underlying z)

/-- Data for a consecutive pair of maximal gaps. The eigenvector either
has a nonzero prefix projection or yields centred rows with a common coupling. -/
def Rows (b : Law (A n)) (μ : Babai.Law B) (u p : ℕ) (d e : ℝ) : Prop :=
  d ≤ e ∨ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (W : Law (A n)) (σ : A n → Equiv.Perm (Tuples n p))
    (U : A n → E →ₗᵢ[ℝ] E) (x : Tuples n p → E),
    RowGap.Eigen W.mass σ U x (1-e) ∧ (∃ i, x i ≠ 0) ∧ RowGap.Poincare W.mass σ d ∧
    ∀ z, x z ≠ 0 → BallRows.CoupledRow (trans b μ u) (underlying z) W
      (RowGap.angular W.mass σ U x z)


end Diameter250.Faster.Independent.WeightedBase
end
