import Reduction.ReadPlainTrim
import Reduction.ReadPlainGridRun
import Reduction.ReadPlainRowTest

/-! Sections 3–4. Use the same two relations, the same density and the
same relabelling law from the size grid through the final row test. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain
open Slot

variable {n a k : ℕ} [NeZero n] {S : Finset (Perms n)} {R r d H : ℝ}
  {μ : Law (ball S r)}

/-- The selected set and all its pins are fixed before we choose the
two rows to distinguish. The count includes the starting singleton. -/
theorem pins_of_trim (h : Plain.Arena S R r k μ)
    (lo : k < a+2) (top : a+2 ≤ Boot.first n)
    (hh : 10000 ≤ H) (budget : 100000*H ≤ (k:ℝ))
    (right : 100000*H ≤ log (n:ℝ))
    (reach : min (a:ℝ) (log (n:ℝ)) ≤ 100002*H)
    {G U : Listing n (a+2) → Prop} (trim : Plain.Trimmed S r G U d) :
    ∃ T W : Finset (Fin n), (T.card:ℝ) ≤ 10^36 * log (n:ℝ) ∧
      Plain.Preserved S R T W ∧ (W.card:ℝ) ≤ n/10 ∧
      exp (-4*H) ≤ (W.card:ℝ)*(d/n) ∧ (W.card:ℝ)*(d/n) ≤ 1/10^10 := by
  have carry : Plain.Carries S r G U := trim.move
  have paths : (n:ℝ)*(2*R) ≤ r := by linarith only [h.radii]
  have low := h.low
  have size := h.toLarge.size
  have ht : 100000*H ≤ ((a+2:ℕ):ℝ) := budget.trans (Nat.cast_le.mpr lo.le)
  obtain ⟨T,W,cost,preserve,few,lower,upper⟩ :=
    Plain.Grid.run (S:=S) (r:=r) (R:=R) (k:=k) (a:=a) (d:=d) (G:=G) (G':=U)
      μ (fun _ hx => hx) (zero_le_one.trans h.base) paths
      (by omega) (by omega) h.room (by omega) h.mix trim.density trim.fibre
      carry hh right ht trim.lower trim.upper
  have cap := Reading.Grid.pin_cost h.toLarge (show a ≤ Boot.first n by omega) hh right reach
  exact ⟨T,W,(Nat.cast_le.mpr cost).trans cap,preserve,few,lower,upper⟩

/-- The sparse inner relation need only be carried into the outer
relation. Only the outer relation must supply the fibre bounds. -/
theorem impossible_trim (h : Plain.Arena S R r k μ)
    (lo : k < a+2) (top : a+2 ≤ Boot.first n) (stride : 100000*(a+2) ≤ 100001*k)
    (hh : 10000 ≤ H) (budget : 100000*H ≤ (k:ℝ))
    (right : 100000*H ≤ log (n:ℝ))
    (reach : min (a:ℝ) (log (n:ℝ)) ≤ 100002*H)
    {G U : Listing n (a+2) → Prop} (trim : Plain.Trimmed S r G U d) : False := by
  obtain ⟨T,W,cost,preserve,few,lower,upper⟩ :=
    Plain.pins_of_trim h lo top hh budget right reach trim
  have gap := (Nat.mul_le_mul_left 3 (top.trans (Boot.first_stage h.toLarge).top)).trans
    h.toLarge.spare
  have valid : ∀ x, G x → Function.Injective x :=
    fun x hx => trim.inj x (trim.sub x hx)
  have carry : Plain.Carries S r G U := trim.move
  exact Plain.Row.grid_impossible (a:=a) (G:=G) (H:=U) (d:=d) (height:=H)
    h (by omega) (by omega) (by omega) trim.lower valid trim.density trim.fibre
    carry budget preserve few lower upper cost

#print axioms Plain.impossible_trim

end Babai.Alt.Reading.Plain
end

