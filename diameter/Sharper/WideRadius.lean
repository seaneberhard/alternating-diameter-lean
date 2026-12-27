import WideSplit
import FlatScale

/-! The bisection budget. One extra bit in the dyadic length costs a
factor of four, absorbed by the existing 0.00001 allowance. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.WideRadius
open PowerBase FlatScale WideSplit

variable {n : ℕ} {S : Finset (A n)}

abbrev x : ℝ := 8980/100000
abbrev y : ℝ := 449/10000
abbrev R (n : ℕ) := (n:ℝ)^(20449/10000:ℝ)
abbrev H (n : ℕ) := K n (x+1/100000)

theorem radius (hn : Room n) : R n ≤ (K n x : ℝ)*(n:ℝ)^2 := by
  have v : R n = (n:ℝ)^y * (n:ℝ)^2 := by
    rw [← rpow_ofNat (n:ℝ) 2, ← rpow_add hn.pos]
    norm_num [R,y]
  rw [v]
  exact mul_le_mul_of_nonneg_right
    ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num [x,y] : y ≤ x)).trans
      (Nat.le_ceil _)) (sq_nonneg _)

theorem law (hn : Room n) {b : Law (A n)} (s : b.support ⊆ ball S (R n)) :
    ∃ ζ : Law (A n), ζ.support ⊆ ball S ((n:ℝ)^2) ∧ PowerBase.Symm ζ ∧
      Controls b ζ (2*(H n:ℝ)) := by
  have h : 1 ≤ (n:ℝ)^y := one_le_rpow hn.one.le (by norm_num [y])
  obtain ⟨i,hi,lt⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
  have len : R n ≤ (((2^(i+1) * n^2 : ℕ):ℝ)) := by
    push_cast
    have v : R n = (n:ℝ)^y * (n:ℝ)^2 := by
      rw [← rpow_ofNat (n:ℝ) 2, ← rpow_add hn.pos]
      norm_num [R,y]
    rw [v]
    exact mul_le_mul_of_nonneg_right lt.le (sq_nonneg _)
  obtain ⟨ζ,sζ,sym,cmp⟩ := dyadic (R:=n^2) (i+1) (s.trans (ball_mono len))
  rw [Nat.cast_pow] at sζ
  refine ⟨ζ,sζ,sym,?_⟩
  have fee : 2 ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have room : 2*(n:ℝ)^x ≤ (H n:ℝ) :=
    (mul_le_mul_of_nonneg_right fee (by positivity)).trans
      ((hn.power (show x + 1/10^12 ≤ x+1/100000 by norm_num)).trans (Nat.le_ceil _))
  have cost : (4:ℝ)^(i+1) ≤ 2*(H n:ℝ) := by
    have q := pow_le_pow_left₀ (by positivity) hi 2
    rw [← pow_mul, mul_comm i, pow_mul, ← rpow_mul_natCast hn.pos.le,
      show y * ((2:ℕ):ℝ) = x by norm_num [x,y], show (2:ℝ)^2 = 4 by norm_num] at q
    rw [pow_succ]
    linarith only [q,room]
  intro X _ _ f
  exact (cmp f).trans (mul_le_mul_of_nonneg_right cost (D_nonneg _ _))

end Diameter250.Faster.Independent.WideRadius
end
