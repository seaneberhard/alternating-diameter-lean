import GridExclusion

/-!
Section 5 with an arbitrary motion fraction ρ. For the fixed-degree
proposition use ρ = min ε 1. The detected amount of nonconstant mass
is ρ*m. Use that amount both for the grid tolerance and for the Young
parameter. The energy and failure estimates use the original word law.
-/

noncomputable section
open Finset Equiv Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.MotionTest
open Core

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]
  {S B : Finset (A n)} {μ : Babai.Law B} {X : Arr P n} {R m A D ρ : ℝ}

/-- The pair comparison detects a displacement on ρ of the letters.
The relative error of the pair law is not divided by ρ. -/
theorem lower (hn : Room n) (mix : μ.Mixes (Tuples n 2) (precision n 2))
    (hρ : 0 < ρ) (hm : 0 < m) (low : m ≤ mass X - centre X) (high : mass X ≤ A)
    {t : ℝ} (ht : 0 < t) (h : Perm (Fin n)) (supp : ρ * (n:ℝ) ≤ (h.support.card:ℝ)) :
    ρ*m / 4 ≤ Core.score X h + 2 * (t * A + μ.mean (err X) / t) := by
  have hn' := hn.size
  have hx : ρ*m ≤ h.support.card * ((mass X - centre X) / (n - 1 : ℝ)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.mpr hn.one)).mpr
    linarith only [mul_pos hρ hm, mul_le_mul_of_nonneg_right supp hm.le,
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg h.support.card)]
  have he : precision n 2 ≤ 1 / 100 := precision_small (by omega) (by decide)
  have hq := mul_le_mul_of_nonneg_right he ((mul_pos hρ hm).le.trans hx)
  have hc := PairScore.estimate (by omega) mix X ht h
  linarith only [mul_pos hρ hm,hx,hq,hc,mul_le_mul_of_nonneg_left high ht.le]

variable [DecidableEq P] [Nonempty P]

/-- Repeated grids exclude a bounded almost invariant array whenever
every nonidentity quotient of two words moves at least ρ*n letters. -/
theorem exclude (hn : Room n) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 ≤ R)
    (motion : ∀ g ∈ ball S (2*R), g ≠ 1 → ρ * (n:ℝ) ≤ (g.val.support.card:ℝ))
    (vol : (n:ℝ)^(K * Fintype.card P * l) / (ball S R).card ≤ 1/4)
    (mix : μ.Mixes (Tuples n 2) (precision n 2))
    (line : lines X A) (hD : ∀ z i, X z i ^ 2 ≤ D)
    (hA : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1)
    (low : m ≤ mass X - centre X)
    (size : (Fintype.card P : ℝ) * (4*A)^2 / (l:ℝ) +
      16*D*A*(n:ℝ) / (l:ℝ)^Fintype.card P ≤ (ρ*m/16)^2/16)
    (conf : (n:ℝ)^2*(1/2:ℝ)^K ≤ 1/4) :
    (ρ*m)^2 / (10^6 * A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hd : 0 ≤ D := (sq_nonneg _).trans (hD (fun _ => 0) 0)
  have high : mass X ≤ A := Law.ex_le_const _ line.1
  have tail := GridTail.grid_tail (l:=l) (K:=K) line hD ha.le hd
    (by positivity : 0 < ρ*m/16) size conf
  obtain ⟨J,hJ⟩ := GridCouple.couple (P:=P) (l:=l) (K:=K) S R
  have energy := GridEnergy.energy S R X J (fun z => (hJ z).1)
    (fun z p hp => ((hJ z).2.1 p hp).2.2)
  have diag : (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).pr (fun p => p.1 = p.2)) ≤ 1/4 :=
    Law.ex_le_const _ fun z => (hJ z).2.2.trans vol
  have bound (z : Fin K → Grid P n l) (hz : ¬¬ good X (ρ*m/16) z)
      (p : Babai.Alt.A n × Babai.Alt.A n) (hp : p ∈ (J z).support) (ne : ¬ p.1 = p.2) :
      ρ*m/4 - ρ*m/16 - 2 * (ρ*m/(32*A)*A + μ.mean (err X)/(ρ*m/(32*A))) ≤
        2 * sampled X z (p.2.val⁻¹ * p.1.val) := by
    obtain ⟨h₁,h₂,_⟩ := (hJ z).2.1 p hp
    have len := mem_ball_mul hr hr (mem_ball_inv h₂) h₁
    rw [← two_mul] at len
    have supp := motion (p.2⁻¹ * p.1) len (fun e => ne (inv_mul_eq_one.mp e).symm)
    have lo := lower hn mix hρ hm low high (by positivity : 0 < ρ*m/(32*A))
      (p.2.val⁻¹ * p.1.val) supp
    have hi := GridExclusion.score_bound (not_not.mp hz) (p.2.val⁻¹ * p.1.val)
    linarith only [lo,hi]
  have price := GridExclusion.averaged (unif (Fin K → Grid P n l)) J
    (fun z => ¬ good X (ρ*m/16) z) (fun p => p.1 = p.2)
    (fun z p => sampled X z (p.2.val⁻¹ * p.1.val))
    (fun z _ => GridExclusion.sampled_nonneg z _) (by linarith only [tail,diag]) bound
  have hma : ρ*m ≤ A := (mul_le_of_le_one_left hm.le hρ1).trans (hm1.trans hA)
  refine le_trans ?_ (GridExclusion.scalar (mul_pos hρ hm) hma
    ((words S R).ex_nonneg _ (GridExclusion.err_nonneg X)) (v:=μ.mean (err X))
    (by linarith only [price, energy]))
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) ha.le)

end Diameter250.Faster.Independent.MotionTest
end
