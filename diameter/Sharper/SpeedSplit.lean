import WideRadius

/-! Bisection at any nonnegative pair exponent. We allow one extra
bisection because the step radius need not be an integer. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.SpeedSplit
open PowerBase WideRadius WideSplit

variable {n : ℕ} {S : Finset (A n)} {c : ℝ}

theorem law (hn : Room n) (hc : 0 ≤ c) {b : Law (A n)}
    (s : b.support ⊆ ball S ((n:ℝ)^(c+y))) :
    ∃ ζ : Law (A n), ζ.support ⊆ ball S ((n:ℝ)^c) ∧ PowerBase.Symm ζ ∧
      Controls b ζ (2*(H n:ℝ)) := by
  have h : 1 ≤ (n:ℝ)^y := one_le_rpow hn.one.le (by norm_num [y])
  obtain ⟨i,hi,lt⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
  let N := ⌊(n:ℝ)^c⌋₊
  have unit : 1 ≤ (n:ℝ)^c := one_le_rpow hn.one.le hc
  have lower : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr (Nat.le_floor (by simpa using unit))
  have upper : (n:ℝ)^c ≤ 2*(N:ℝ) := by
    have bnd : (n:ℝ)^c < (N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [lower,bnd]
  have len : (n:ℝ)^(c+y) ≤ ((2^(i+2) * N : ℕ):ℝ) := by
    push_cast
    rw [rpow_add hn.pos, mul_comm ((n:ℝ)^c), pow_succ _ (i+1), mul_assoc]
    exact mul_le_mul lt.le upper (by positivity) (by positivity)
  obtain ⟨ζ,sζ,sym,cmp⟩ := dyadic (R:=N) (i+2) (s.trans (ball_mono len))
  have nr : (N:ℝ) ≤ (n:ℝ)^c := Nat.floor_le (by positivity)
  refine ⟨ζ,sζ.trans (ball_mono nr),sym,?_⟩
  have fee : 8 ≤ log (n:ℝ)^10 :=
    (show 8 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have room : 8*(n:ℝ)^x ≤ (H n:ℝ) :=
    (mul_le_mul_of_nonneg_right fee (by positivity)).trans
      ((hn.power (show x + 1/10^12 ≤ x+1/100000 by norm_num)).trans (Nat.le_ceil _))
  have cost : (4:ℝ)^(i+2) ≤ 2*(H n:ℝ) := by
    have q := pow_le_pow_left₀ (by positivity) hi 2
    rw [← pow_mul, mul_comm i, pow_mul, ← rpow_mul_natCast hn.pos.le,
      show y * ((2:ℕ):ℝ) = x by norm_num [x,y], show (2:ℝ)^2 = 4 by norm_num] at q
    rw [pow_add]
    linarith only [q,room]
  intro X _ _ f
  exact (cmp f).trans (mul_le_mul_of_nonneg_right cost (D_nonneg _ _))

end Diameter250.Faster.Independent.SpeedSplit
end
