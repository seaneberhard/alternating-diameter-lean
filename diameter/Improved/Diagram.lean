import Improved.Arcs

/-!
# The graph obstruction before fixing a prefix
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}

variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}

variable {X Y Z : Finset (Tuples n (k+2))}

structure Full (S : Finset (A n)) (r : ℝ) (k : ℕ) (P : Finset (Fin n))
    (G H : Arcs n) (d : ℕ) : Prop where
  pos : 0 < d
  half : 100*d ≤ 51*(n-(k+1))
  pins : P.card = k
  sub : G ⊆ H
  bounded : Bounded H d
  edges : (1-2*δ n)*n*d ≤ (G.card:ℝ)
  avoids : ∀ {x y}, (x,y) ∈ G → x ∉ P ∧ y ∉ P
  acts : Action S r P G H

end Diameter250.Initial
