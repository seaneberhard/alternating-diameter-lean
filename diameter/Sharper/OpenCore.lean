import BallRows
import GridError
import Covariance

/-! Normalisation for the repeated-grid proof of the fixed-degree gap. -/
noncomputable section
open Finset Real Babai.Alt Vtlean.NonVN Equiv
namespace Diameter250.Faster.Independent.Core
variable {n : ℕ} {P : Type} [Fintype P] [NeZero n]

abbrev Input (P : Type) (n : ℕ) := P → Fin n
abbrev Arr (P : Type) (n : ℕ) := Input P n → Fin n → ℝ
def move (g : A n) (z : Input P n) : Input P n := fun i => g.val (z i)
def mass (X : Arr P n) : ℝ := (unif (Input P n)).ex fun z => ∑ i, X z i ^ 2
def centre (X : Arr P n) : ℝ := (unif (Input P n)).ex fun z => (∑ i, X z i)^2 / (n:ℝ)
def dist (X Y : Arr P n) : ℝ := (unif (Input P n)).ex fun z => ∑ i, (X z i - Y z i)^2
def shift (X : Arr P n) (g : A n) : Arr P n := fun z i => X (move g z) (g.val i)
def err (X : Arr P n) (g : A n) : ℝ := dist X (shift X g)
def edge (X : Arr P n) (i j : Fin n) : ℝ :=
  (unif (Input P n)).ex fun z => (X z i - X z j)^2
def score (X : Arr P n) (h : Perm (Fin n)) : ℝ := ∑ i, edge X i (h i)
def lines [DecidableEq P] (X : Arr P n) (A : ℝ) : Prop :=
  (∀ z, ∑ i, X z i ^ 2 ≤ A) ∧
  (∀ (z : Input P n) (c : P) (i : Fin n), ∑ a, X (Function.update z c a) i ^ 2 ≤ A)

variable {l K : ℕ}
abbrev Grid (P : Type) (n l : ℕ) := P → Fin l → Fin n
abbrev Index (P : Type) (l : ℕ) := P → Fin l
def pick (z : Grid P n l) (i : Index P l) : Input P n := fun c => z c (i c)
def avg [NeZero l] (Y : Input P n → ℝ) (z : Grid P n l) : ℝ :=
  (unif (Index P l)).ex fun i => Y (pick z i)
def many [NeZero l] [NeZero K] (Y : Input P n → ℝ) (z : Fin K → Grid P n l) : ℝ :=
  (unif (Fin K)).ex fun k => avg Y (z k)
def dif (X : Arr P n) (a b : Fin n) (z : Input P n) : ℝ := (X z a - X z b)^2
def sampled [NeZero l] [NeZero K] (X : Arr P n) (z : Fin K → Grid P n l)
    (h : Perm (Fin n)) : ℝ := ∑ i, many (dif X i (h i)) z
def good [NeZero l] [NeZero K] (X : Arr P n) (η : ℝ) (z : Fin K → Grid P n l) : Prop :=
  ∀ i j, edge X i j ≤ 2 * many (dif X i j) z + η/(n:ℝ)
def words (S : Finset (A n)) (R : ℝ) := unifOn (ball S R) ⟨1,one_ball _ _⟩

def ker (X : Arr P n) (τ : ℝ) : Arr P n := fun z i => max 0 (X z i ^ 2 - τ)
def weight (H : Arr P n) : ℝ := (unif (Input P n)).ex fun z => ∑ i, H z i
def variation (H : Arr P n) (g : A n) : ℝ :=
  (unif (Input P n)).ex fun z => ∑ i, |H z i - shift H g z i|
def cap (X : Arr P n) (τ : ℝ) : Arr P n :=
  fun z i => max (-√τ) (min (√τ) (X z i))
abbrev Rest (c : P) := {i : P // i ≠ c}
abbrev Branch (c : P) := P ⊕ Rest c
variable [DecidableEq P]
def fill (c : P) (a : Fin n) (y : Input (Rest c) n) : Input P n :=
  fun i => if e : i = c then a else y ⟨i,e⟩
def joint (c : P) (H : Arr P n) : Arr (Branch c) n :=
  fun z i => ∑ a, H (z ∘ Sum.inl) a * H (fill c a (z ∘ Sum.inr)) i
def more (c : P) (X : Arr P n) (τ : ℝ) : Arr (Branch c) n :=
  fun z i => √(joint c (ker X τ) z i)
def left (H : Arr P n) (a : Fin n) : ℝ :=
  n * (unif (Input P n)).ex (fun z => H z a)
def right (c : P) (H : Arr P n) (a : Fin n) : ℝ :=
  (unif (Input (Rest c) n)).ex fun y => ∑ i, H (fill c a y) i

end Diameter250.Faster.Independent.Core
end
