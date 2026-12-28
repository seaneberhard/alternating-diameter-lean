import Six.NestGraph
import Six.NestBranch

/-! The first use of each oriented unit jump in the two tours, omitting
the jumps to their distinguished roots (paper.tex lines 920–931). -/
noncomputable section
open Classical Finset
namespace Six.NestUnitSize
open NestPattern NestBranch NestGraph

variable {q r : ℕ} [NeZero q] (s : Script q) (P : Pattern r q)

def first := univ.filter fun x : Pos r q =>
  x.2 ≠ 0 ∧ (jump s x = 1 ∨ jump s x = -1) ∧
    ¬∃ y : Pos r q, y.2 ≠ 0 ∧ tick y < tick x ∧ colour s x = colour s y ∧
      ((jump s x = jump s y ∧ label P (prev x) = label P (prev y)) ∨
       (jump s x = -jump s y ∧ label P (prev x) = label P y))

theorem mem_first (x : Pos r q) :
    x ∈ first s P ↔ x.2 ≠ 0 ∧ (jump s x = 1 ∨ jump s x = -1) ∧
    ¬∃ y : Pos r q, y.2 ≠ 0 ∧ tick y < tick x ∧ colour s x = colour s y ∧
      ((jump s x = jump s y ∧ label P (prev x) = label P (prev y)) ∨
       (jump s x = -jump s y ∧ label P (prev x) = label P y)) := by
  simp only [first, mem_filter, mem_univ, true_and]

def endAt (x : Pos r q) (a : Bool) : (Bool × Pos r q) × ℤ :=
  ((colour s x, if a then label P (prev x) else label P x), if a then jump s x else -jump s x)

end Six.NestUnitSize
