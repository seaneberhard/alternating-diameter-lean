import TrimFixed
import Quarter
import RichVolume

/-! Keep the fixed-letter lower bound while trimming, using any tuple
law that supplies the required pair kernel. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.RampWitness

def Witness {n : ℕ} (S : Finset (A n)) (u : ℝ) (a : ℕ) : Prop :=
  ∃ g ∈ ball S ((n:ℝ)^(u+768/10000)), g ≠ 1 ∧ (n:ℝ)^((a:ℝ)/1000) < ((fixed g).card:ℝ)

theorem trim {n a j : ℕ} {q d u : ℝ} {S : Finset (A n)} (hn : Room n)
    (t : Size n q) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (large : (n:ℝ)^5 < diam S) (lo : 161/100 ≤ u) (hi : u ≤ 2) (hd : u+768/10000 ≤ d) (ha : a ≤ 900)
    (wit : Witness S u a) (hj : 2 ≤ j)
    (law : Level S ((n:ℝ)^d) j) :
    ∃ g ∈ ball S ((1000*log (n:ℝ))^2*((n:ℝ)^d)),
      q^a ≤ ((fixed g).card:ℝ) ∧ ((fixed g).card:ℝ) ≤ q^955 := by
  obtain ⟨g,hg,ne,lower⟩ := wit
  have cap : 4*((Babai.Alt.fixed g).card:ℝ) ≤ 3*n := by
    have rad : (n:ℝ)^(u+768/10000) ≤ 2*BallSizes.radius n := by
      unfold BallSizes.radius
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num))
      exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hi])
    have movedMany := Quarter.quarter_grid hn gen large.not_ge g (ball_mono rad hg) ne
    have c : 4*(Babai.Alt.fixed g).card ≤ 3*n := by have := fixed_count g; omega
    exact_mod_cast c
  rw [RichVolume.power t a] at lower
  have up := rpow_le_rpow_of_exponent_le hn.one.le hd
  exact TrimFixed.trim_at hj t (one_le_rpow hn.one.le (by linarith only [lo,hd])) law
    (ball_mono up hg) ne cap (pow_nonneg t.pos.le a)
    (pow_le_pow_right₀ t.one ha) lower.le

end Diameter250.Faster.Independent.RampWitness
end
