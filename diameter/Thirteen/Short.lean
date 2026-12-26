import Improved.Route

/-! Bounded paths used by the second exit. All lengths here count letters
from B. We pay the cost of the generators of B on returning to S. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.XIII
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ}

def pathLength (n : ℕ) : ℝ := 50*log (n:ℝ)

lemma pathLength_one {n : ℕ} (hn : Large n) : 1 ≤ pathLength n := by
  unfold pathLength
  linarith only [hn.L]

def bigPart (B : Finset (A n)) : Finset (Fin n) :=
  univ.filter fun x => 10^8 < (orb (gen B) x).card

def ShortCross (B : Finset (A n)) (E : Finset (Fin n × Fin n)) (c : A n) : Prop :=
  ∀ x ∈ bigPart B, ∀ y ∈ bigPart B, x ≠ y →
    ∃ u ∈ ball B (10^9), (c.val (u.val x), c.val (u.val y)) ∈ E

def Near (B : Finset (A n)) (c : A n) (z : Fin n) : Prop :=
  ∀ x ∈ orb (gen (insert c B)) z,
    ∃ u ∈ ball (insert c B) (10^12), u.val x ∈ bigPart B

def Hub (B : Finset (A n)) (E : Finset (Fin n × Fin n)) (x y : Fin n) (q : ℝ) : Prop :=
  (1-(q^6)⁻¹)*(n:ℝ)^2 < (E.card:ℝ) ∧
  ∀ e ∈ E, ∃ u ∈ ball B (pathLength n), (u.val x,u.val y) = e

/-- The parameter q records the density scale used to obtain the paths. -/
def PairReach (B : Finset (A n)) (z : Fin n) (q : ℝ) : Prop :=
  ∀ a ∈ orb (gen B) z, ∀ b ∈ orb (gen B) z, a ≠ b →
  ∀ c ∈ orb (gen B) z, ∀ d ∈ orb (gen B) z, c ≠ d →
    ∃ u ∈ ball B (10^15*pathLength n), u.val a = c ∧ u.val b = d

end Diameter250.XIII
