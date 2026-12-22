import Reduction.ReadPlainArena
import Reduction.ReadMixedSmooth
import Reduction.Statistics

/-! §4. The five queried images consist of a row and at most four columns.
The fourth moment in Slot.Pair is already valid for arbitrary laws. -/

noncomputable section
open Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain.Pair

variable {n k : ℕ} {B S : Finset (Perms n)} {r R : ℝ}
  {μ : Law B} {ν : Law (ball S r)}

/-- Five images suffice even if the law has support of both parities. -/
theorem compare_law (mix : μ.Mixes (Tuples n k) (precision n k))
    (hk : 5 ≤ k) (hn : k ≤ n) : Slot.Pair.Compare μ id := by
  intro U l F q b
  change μ.mean F ≤ 2 * (randomPerm n).mean F
  have d := (abs_le.mp (MixedSmooth.query_diff mix hn (l.trans hk) q b)).2
  have u := mul_le_mul_of_nonneg_right (precision_lt (by omega : 1 ≤ k) (by omega : 2 ≤ n)).le
    ((randomPerm n).lower F 0 (fun v _ => b v))
  linarith only [d,u]

theorem compare_arena (h : Arena S R r k ν) : Slot.Pair.Compare ν id :=
  compare_law h.mix (le_trans (by decide) h.low) (Nat.le_of_add_right_le h.room)

#print axioms compare_arena
end Babai.Alt.Reading.Plain.Pair
end
