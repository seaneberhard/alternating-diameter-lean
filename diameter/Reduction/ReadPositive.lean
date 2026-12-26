import Reduction.DirectBlock

/-! The kernel is a nonnegative mixture of requests to match specified labels. -/
open Finset
namespace Babai.Alt.Reading

def Positive {p : ℕ} (K : Finset (Fin p) → ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (C : T → ℝ) (D : T → Finset (Fin p)),
    (∀ t, 0 ≤ C t) ∧ ∀ I, K I = ∑ t, if D t ⊆ I then C t else 0

end Babai.Alt.Reading
