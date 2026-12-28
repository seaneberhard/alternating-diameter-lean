import Six.CostTrainData
import Six.CostTrainRow
import Six.CostTrainTail

/-! Exact checks for all 409 training fees, lines 3123–3149. -/
namespace Six.CostTrain
open CostTrainRow (Row rows)

def tests (c : Column) : List Row :=
  if c.delta = 100 then rows else rows.take 12

def check (v : Column) (r : Row) (w : Evidence) : Bool :=
  decide (1 ≤ r.b ∧ 0 < v.G ∧ 0 < v.H ∧
    CostTrainPrice.thetaCheck r.b r.s r.p v.H v.G w.T = true ∧
    CostTrainXi.check r.N (100*r.b-1) v.H v.G w.X w.es = true ∧
    CostTrainTail.check v.delta v.t v.i r.A r.D w.Z = true ∧
    CostTrainPrice.check r.c r.p v.t w.T w.X w.Z = true)

/-- Reject unequal lengths, including any omitted terminal entry. -/
def covers {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && covers f xs ys
  | _, _ => false

theorem covers_sound {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β}
    (h : covers f xs ys = true) (x : α) (hx : x ∈ xs) : ∃ y, f x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp [covers] at h
    | cons b ys =>
      rw [covers, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, h.1⟩
      · exact ih h.2 hx

def review (v : Column) (ws : List Evidence) := covers (check v) (tests v) ws

theorem count : columns.length = 34 ∧ (columns.flatMap tests).length = 409 := by
  decide +kernel

theorem verified : covers review columns allBounds = true := by
  decide +kernel

end Six.CostTrain
