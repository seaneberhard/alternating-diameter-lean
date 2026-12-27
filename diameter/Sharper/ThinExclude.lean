import MotionTest
import ThinCouple
import ThinEnergy

/-! The repeated grid test for a weighted law keeps both marginals
unchanged even when all of the sampled lists are fixed. -/

noncomputable section
open Finset Equiv Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinExclude
open Core

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]
  {b : Law (A n)} {B : Finset (A n)} {μ : Babai.Law B} {X : Arr P n} {M m A D ρ : ℝ}

variable [DecidableEq P] [Nonempty P]

/-- Repeated grids exclude a bounded almost invariant array whenever
every nonidentity quotient of two support points moves at least ρ*n letters. -/
theorem exclude (hn : Room n) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (atoms : ∀ g, b.mass g ≤ M)
    (motion : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      ρ * (n:ℝ) ≤ ((h⁻¹ * g).val.support.card:ℝ))
    (vol : (n:ℝ)^(K * Fintype.card P * l) * M ≤ 1/4)
    (mix : μ.Mixes (Tuples n 2) (precision n 2))
    (line : lines X A) (hD : ∀ z i, X z i ^ 2 ≤ D)
    (hA : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1)
    (low : m ≤ mass X - centre X)
    (size : (Fintype.card P : ℝ) * (4*A)^2 / (l:ℝ) +
      16*D*A*(n:ℝ) / (l:ℝ)^Fintype.card P ≤ (ρ*m/16)^2/16)
    (conf : (n:ℝ)^2*(1/2:ℝ)^K ≤ 1/4) :
    (ρ*m)^2 / (512 * A) ≤ b.ex (err X) + μ.mean (err X) := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hd : 0 ≤ D := (sq_nonneg _).trans (hD (fun _ => 0) 0)
  have high : mass X ≤ A := Law.ex_le_const _ line.1
  have tail := GridTail.grid_tail (l:=l) (K:=K) line hD ha.le hd
    (by positivity : 0 < ρ*m/16) size conf
  obtain ⟨J,hJ⟩ := ThinCouple.couple (P:=P) (l:=l) (K:=K) b atoms
  have energy := ThinEnergy.energy b X J (fun z => (hJ z).1)
    (fun z p hp => ((hJ z).2.1 p hp).2.2)
  have diag : (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).pr (fun p => p.1 = p.2)) ≤ 1/4 :=
    Law.ex_le_const _ fun z => (hJ z).2.2.trans vol
  have bound (z : Fin K → Grid P n l) (hz : ¬¬ good X (ρ*m/16) z)
      (p : Babai.Alt.A n × Babai.Alt.A n) (hp : p ∈ (J z).support) (ne : ¬ p.1 = p.2) :
      ρ*m/4 - ρ*m/16 - 2 * (ρ*m/(32*A)*A + μ.mean (err X)/(ρ*m/(32*A))) ≤
        2 * sampled X z (p.2.val⁻¹ * p.1.val) := by
    obtain ⟨h₁,h₂,_⟩ := (hJ z).2.1 p hp
    have supp := motion p.1 h₁ p.2 h₂ ne
    have lo := MotionTest.lower hn mix hρ hm low high (by positivity : 0 < ρ*m/(32*A))
      (p.2.val⁻¹ * p.1.val) supp
    have hi := GridExclusion.score_bound (not_not.mp hz) (p.2.val⁻¹ * p.1.val)
    linarith only [lo,hi]
  have price := GridExclusion.averaged (unif (Fin K → Grid P n l)) J
    (fun z => ¬ good X (ρ*m/16) z) (fun p => p.1 = p.2)
    (fun z p => sampled X z (p.2.val⁻¹ * p.1.val))
    (fun z _ => GridExclusion.sampled_nonneg z _) (by linarith only [tail,diag]) bound
  have hma : ρ*m ≤ A := (mul_le_of_le_one_left hm.le hρ1).trans (hm1.trans hA)
  exact GridExclusion.scalar (mul_pos hρ hm) hma
    (b.ex_nonneg _ (GridExclusion.err_nonneg X)) (v:=μ.mean (err X))
    (by linarith only [price, energy])

end Diameter250.Faster.Independent.ThinExclude
end
