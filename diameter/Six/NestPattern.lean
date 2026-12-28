import Six.NestKernel
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Ring.Fin

/-!
# The cyclic jump pattern for two marked walks

Paper.tex 912–935. Tour positions carry jumps to the next letter.
A diagram is the equivalence relation of coincident letters.
-/

noncomputable section
open Equiv Classical

namespace Six.NestPattern

structure Script (q : ℕ) [NeZero q] where
  colour : Fin q → Bool
  jump : Fin q → ℤ
  alternates : ∀ i, colour (i+1) = !colour i
  valid : ∀ i, jump i = -2 ∨ jump i = -1 ∨ jump i = 1 ∨ jump i = 2

abbrev Pos (r q : ℕ) := Fin r × Fin q
abbrev Pattern (r q : ℕ) := Setoid (Pos r q)

variable {q r : ℕ} [NeZero q]

def Script.unit (s : Script q) (i : Fin q) : Prop := s.jump i = 1 ∨ s.jump i = -1

def Script.Bad (s : Script q) : Prop :=
  (∃ c : Fin q, c ≠ 0 ∧ ∀ i, s.unit i → s.unit (c+i) → s.jump i = s.jump (c+i)) ∨
  (∃ c : Fin q, ∀ i, s.unit i → s.unit (c-i) → s.jump i = -s.jump (c-i))

def Follows {X : Type*} (A B : Perm X) (s : Script q) (v : Fin q → X) : Prop :=
  ∀ i, let g := if s.colour i then B else A
       (g ^ (s.jump i)) (v i) = v (i+1) ∧ v i ≠ v (i+1) ∧
         (s.jump i = 1 ∨ s.jump i = -1 → g (g (v i)) ≠ v i)

structure Cycle (s : Script q) (P : Pattern r q) : Prop where
  start : ∀ a b, P.r (a,0) (b,0) → a = b
  moves : ∀ a i, ¬P.r (a,i) (a,i+1)
  forward : ∀ a b i j, P.r (a,i) (b,j) → s.colour i = s.colour j →
    P.r (a,i+1) (b,j+1) ∧ (s.unit i → s.unit j → s.jump i = s.jump j)
  backward : ∀ a b i j, P.r (a,i) (b,j+1) → s.colour i = s.colour j →
    P.r (a,i+1) (b,j) ∧ (s.unit i → s.unit j → s.jump i = -s.jump j)

instance (r q : ℕ) : Finite (Pattern r q) :=
  Finite.of_injective (fun P : Pattern r q => P.r) (by
    intro a b eq
    exact Setoid.ext fun i j => iff_of_eq (congrFun (congrFun eq i) j))

end Six.NestPattern
