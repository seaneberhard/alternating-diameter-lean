import Six.OrbitConversion
import Faster.ShortRamp
import Improved.Factor

/-!
# Returning to bounded trace

The low levels use the consecutive-power comparison of Improved.ThinSpectral.
The high levels use the binomial estimate of Improved.Middle with fifty
times the discarded length as its parameter. This implements paper.tex,
lines 525–535, and applies with either set of opening parameters.
-/
noncomputable section
open Real Equiv Finset GroupDiameter Babai.Alt Diameter250 Diameter250.Shuffle

namespace Six.OrbitSpectral

variable {n t m v ℓ : ℕ} {ν : Law (Perm (Fin n))}

/-- The exact price of losing ℓ-v positions in the high levels. -/
theorem shorten (band : Band n t) (tv : t ≤ v) (vℓ : v ≤ ℓ)
    (size : ℓ ≤ 2*t) (near : 500*v ≤ 501*t)
    (pd : PositiveDefinite ν) (before : fixedTuples t (ν^255) ≤ 3/2)
    (extra : fixedTuples ℓ (ν^256) ≤ exp (((ℓ-v:ℕ):ℝ)/20) / 2000) :
    fixedTuples v (ν^256) ≤ 3/2 := by
  have htn := band.n_room
  let d := ((ℓ-v:ℕ):ℝ)/20
  have each (i : ℕ) (hi : i ∈ Icc 1 n) :
      (v.choose i:ℝ) * levelTrace i (ν^256) ≤
        999/1000 * (t.choose i * levelTrace i (ν^255)) +
        exp (-d) * (ℓ.choose i * levelTrace i (ν^256)) := by
    have bp := (pd.pow 255).levelTrace_nonneg i
    have ap := (pd.pow 256).levelTrace_nonneg i
    rcases le_total (4*i) t with lo|high
    · exact le_add_of_le_of_nonneg
        (Fast.low_power pd (by omega) (by linarith only [before]) lo
          (mem_Icc.mp hi).1 tv near) (by positivity)
    have gap : (v:ℝ) + ((50*(ℓ-v):ℕ):ℝ)/50 ≤ ℓ := by
      rw [Nat.cast_mul, Nat.cast_sub vℓ]
      push_cast
      linarith
    have bound := shorten_high (by have := band.roomy.size;omega) high size gap
    rw [show ((50*(ℓ-v):ℕ):ℝ)/1000 = d by unfold d; push_cast; ring] at bound
    exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right bound ap).trans (mul_assoc ..).le)
  have total := Finset.sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at total
  have paid := mul_le_mul_of_nonneg_left extra (exp_pos (-d)).le
  rw [← mul_div_assoc, show exp (-d) * exp (((ℓ-v:ℕ):ℝ)/20) = 1 by
    rw [←exp_add]; unfold d; rw [neg_add_cancel,exp_zero]] at paid
  rw [fixedTuples_eq_sum_levels (by omega)] at before paid ⊢
  linarith only [total, before, paid, exp_pos (-d)]

/-- The hypothesis is on the larger tuple length ℓ from the random block
count. Its power on the positive law is 256, while the input power is 255. -/
theorem step (band : Band n t) (tv : t ≤ v) (vℓ : v ≤ ℓ)
    (size : ℓ ≤ 2*t) (near : 500*v ≤ 501*t)
    (pd : PositiveDefinite ν) (before : collisions t (ν^m) ≤ 3/2)
    (extra : fixedTuples ℓ (((ν^2)^((m+254)/255))^256) ≤ exp (((ℓ-v:ℕ):ℝ)/20)/2000) :
    collisions v (ν^(Fast.longer m)) ≤ 3/2 := by
  let k := (m+254)/255
  have padded : collisions t (ν^(k*255)) ≤ 3/2 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k*255 by unfold k; omega)
    rw [hj,pow_add]
    exact (le_min_iff.mp collisions_mul_le_min).1.trans before
  rw [Fast.collision_power pd, pow_mul] at padded
  rw [Fast.longer, Fast.collision_power pd, mul_comm 256,pow_mul]
  exact shorten band tv vℓ size near ((pd.pow 2).pow k) padded extra

end Six.OrbitSpectral
