import Reduction.Tails

/-! Subtract all ambiguous rows from the number of true tests.
Two arrays with a large difference and the same key must agree often. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails Rates
variable {n m d h : ℕ} {S J B : Finset (A n)} {μ : Law B}
    {D : Fin n → Finset (Fin n)} {s w H a r ρ ξ θ G L : ℝ}

def close (L : ℝ) (Y Z : A n) : Prop :=
  L ≤ ((univ.filter fun i : Fin n => Y.val i = Z.val i).card:ℝ)

def Cap (B : Finset (A n)) (L G : ℝ) : Prop :=
  ∀ Z ∈ B, ((B.filter fun Y => close L Y Z).card:ℝ) ≤ G

def rightCount (D : Fin n → Finset (Fin n)) (V Y : ArrayG n d) : ℝ :=
  ∑ x, bit (passes D x x V Y)

def wrongCount (D : Fin n → Finset (Fin n)) (V Y : ArrayG n d) : ℝ :=
  ∑ x, bit (∃ z, x ≠ z ∧ passes D x z V Y)

def score (D : Fin n → Finset (Fin n)) (V Y : ArrayG n d) : ℝ :=
  rightCount D V Y - wrongCount D V Y

def good (D : Fin n → Finset (Fin n)) (L : ℝ) (V Y : ArrayG n d) : Prop :=
  L < score D V Y

end Babai.Alt.Agreement
end
