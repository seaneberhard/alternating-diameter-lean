import Ten.HarmonicSum
import Ten.ChangeSlots
import Ten.SumTrace
import Mathlib.Data.Nat.Choose.Sum

/-!
# Multiplicities without a branching rule

The trace on injections from an s-element set is the sum over degrees
r ≤ s of the degree-r harmonic trace with multiplicity s.choose r.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {I K X : Type*} [Fintype I] [Fintype K] [Fintype X]
    (w : K → ℝ) (g : K → Perm X)

theorem decomp_single (large : 2 * Fintype.card I ≤ Fintype.card X)
    (S : Finset I) (u : space ↥S X) :
    decomp large (Pi.single S u) = pull S u.val := glue_single S u

theorem subtrace (large : 2 * Fintype.card I ≤ Fintype.card X) (k : ℕ) :
    ((Twist.matrix I w g)^k).trace = ∑ S : Finset I, mass w g ↥S k := by
  have h (S : Finset I) (u : space ↥S X) :
      op w g I (decomp large (Pi.single S u)) =
        decomp large (Pi.single S (piece w g ↥S u)) := by
    rw [decomp_single,decomp_single]
    exact on_pull w g S u.val
  have e := trace_over (fun S : Finset I => space ↥S X) (decomp large) (op w g I)
    (fun S => piece w g ↥S) h k
  rw [op_matrix,← Matrix.toLin'_pow,Matrix.trace_toLin'_eq] at e
  exact e

theorem harmonic_trace (large : 2 * Fintype.card I ≤ Fintype.card X) (k : ℕ) :
    ((Twist.matrix I w g)^k).trace =
      ∑ r ∈ range (Fintype.card I + 1),
         ((Fintype.card I).choose r : ℝ) * mass w g (Fin r) k := by
  rw [subtrace w g large]
  let a := fun r => mass w g (Fin r) k
  have eq (S : Finset I) : mass w g ↥S k = a S.card :=
    change_mass (Fintype.equivFinOfCardEq (Fintype.card_coe S)) w g k
  have e := sum_powerset_apply_card a (x:=(univ : Finset I))
  simp only [powerset_univ,card_univ,nsmul_eq_mul] at e
  simp only [eq]
  exact e

end Ten.Harmonic

#print axioms Ten.Harmonic.harmonic_trace
