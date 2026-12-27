import OpenCore

/-! Fully normalized arrays for the common-output product construction. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.StarBase
open Core
variable {n : ℕ} [NeZero n] {P : Type} [Fintype P]

def avgF (F : Arr P n) : ℝ :=
  (unif (Input P n)).ex fun z => (unif (Fin n)).ex fun a => F z a

def changeF (F : Arr P n) (g : A n) : ℝ :=
  (unif (Input P n)).ex fun z => (unif (Fin n)).ex fun a => |F z a - shift F g z a|

def Q (F : Arr P n) (a b : Fin n) : ℝ :=
  (unif (Input P n)).ex fun z => F z a * F z b

def J (I : Type) [Fintype I] (F : Arr P n) (w : I → Input P n) : ℝ :=
  (unif (Fin n)).ex fun a => ∏ i, F (w i) a

def Jshift {I : Type} [Fintype I] (F : Arr P n) (s : I → A n) (w : I → Input P n) : ℝ :=
  (unif (Fin n)).ex fun a => ∏ i, shift F (s i) (w i) a

def Jflat (I : Type) [Fintype I] (F : Arr P n) (w : Input (I × P) n) : ℝ :=
  J I F (Function.curry w)

end Diameter250.Faster.Independent.StarBase
end
