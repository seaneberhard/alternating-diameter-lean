import OpenCore
import FixedMass
import LargeBall

/-! Coordinate conventions for the fixed-degree induction. -/
noncomputable section
open Finset Real Babai.Alt Vtlean.NonVN Equiv
namespace Diameter250.Faster.Independent.Coord
open Core
variable {n p : ℕ}

def flat (z : Tuples n (p+1)) : Input (Fin p) n × Fin n :=
  (fun i => (SplitEigen.coords z).1 i, (SplitEigen.coords z).2)
def face (c : Option (Fin p)) (z : Tuples n (p+1)) : Tuples n p :=
  match c with
  | none => (SplitEigen.coords z).1
  | some i => ((Fin.castAddEmb 1).trans
      (Equiv.swap (Fin.castAdd 1 i) (Fin.natAdd p (0 : Fin 1))).toEmbedding).trans z

def raw (f : Tuples n (p+1) → ℝ) (z : Input (Fin p) n) (i : Fin n) : ℝ :=
  ∑ t, if flat t = (z,i) then f t else 0
def tensor (f : Tuples n (p+1) → ℝ) : Arr (Fin p) n :=
  fun z i => √((n:ℝ)^p) * raw f z i
def liftAct (g : A n) : Perm (Tuples n (p+1)) := MulAction.toPerm g
def clip (f : Tuples n (p+1) → ℝ) (τ : ℝ) (t : Tuples n (p+1)) : ℝ := by
  classical
  exact if ∃ c, face c t ∈ FixedMass.heavy (face c) f τ then 0 else f t

def dev (f : Tuples n (p+1) → ℝ) (g : A n) : ℝ :=
  ∑ t, (f (g • t) - f t)^2
end Diameter250.Faster.Independent.Coord
end
