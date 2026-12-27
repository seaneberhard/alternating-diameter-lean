import VariableWalk
import PowerBase

/-! The forward law for independent words, with arbitrary first marginal. -/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN

namespace Diameter250.Faster.Independent.WeightedForward
open JointWords (words words_ex)

variable {n : ℕ} {B : Finset (A n)}

/-- Sample the auxiliary word first so that the same draw can be used in both rows. -/
def forward (b : Law (A n)) (μ : Babai.Law B) : Law (A n) :=
  (words μ).bind fun v => b.map fun g => g * v

theorem forward_eq (b : Law (A n)) (μ : Babai.Law B) :
    forward b μ = PowerBase.conv b (words μ) := by
  apply Law.ext'
  intro f
  simp only [forward, Law.ex_bind, Law.ex_map, PowerBase.conv_ex]
  exact Law.ex_comm (words μ) b (fun v g => f (g * v))

lemma forward_ex (b : Law (A n)) (μ : Babai.Law B) (f : A n → ℝ) :
    (forward b μ).ex f = b.ex (fun g => μ.mean fun v => f (g * v)) := by
  rw [forward_eq, PowerBase.conv_ex]
  exact Law.ex_congr b fun g => words_ex μ (fun v => f (g * v))

end Diameter250.Faster.Independent.WeightedForward
end
