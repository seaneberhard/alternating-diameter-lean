import Faster.Log

/-! The reciprocal fibre size and the error in changing the law are
each at most the off-diagonal bound without its factor of two. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.XIII

variable {n k q : ℕ} {S : Finset (A n)} {r : ℝ}

theorem transfer_price13 (hn : Room n) (hk : start n ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hq : q = (146*k+999)/1000)
    (lev : Level S r k) :
    4 * (exp (-(29/1000:ℝ)*volume S r) + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) +
        (n:ℝ)^((q:ℝ) - (349/2000:ℝ)*k) ≤ (n:ℝ)^(-(1886/10000:ℝ)*q) := by
  have large := hn.start_low.trans hk
  have upper : 10000 * (q:ℝ) ≤ 1461 * (k:ℝ) := by
    exact_mod_cast (show 10000*q ≤ 1461*k by omega)
  have lower : 1100 ≤ (q:ℝ) := by
    exact_mod_cast (show 1100 ≤ q by omega)
  have diag : exp (-(29/1000:ℝ)*volume S r) ≤ (n:ℝ)^(-(1896/10000:ℝ)*q) := by
    rw [Real.rpow_def_of_pos hn.pos, Real.exp_le_exp]
    linarith only [level_volume hn lev small,
      mul_le_mul_of_nonneg_right upper hn.plus.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hn.plus.le]
  have err : (n:ℝ)^((q:ℝ) - (349/2000:ℝ)*k) ≤ (n:ℝ)^(-(1896/10000:ℝ)*q) := by
    apply Real.rpow_le_rpow_of_exponent_le hn.one.le
    linarith only [upper, Nat.cast_nonneg (α:=ℝ) k]
  have factor : 13 ≤ (n:ℝ)^((1/1000:ℝ)*q) := by
    have big : 10000 ≤ (n:ℝ) := by exact_mod_cast hn.size
    have h := Real.rpow_le_rpow_of_exponent_le hn.one.le
      (show (1:ℝ) ≤ (1/1000:ℝ)*q by linarith only [lower])
    rw [Real.rpow_one] at h
    linarith only [big,h]
  calc
    _ ≤ 13 * (n:ℝ)^(-(1896/10000:ℝ)*q) := by linarith only [diag,err]
    _ ≤ (n:ℝ)^((1/1000:ℝ)*q) * (n:ℝ)^(-(1896/10000:ℝ)*q) :=
      mul_le_mul_of_nonneg_right factor (Real.rpow_pos_of_pos hn.pos _).le
    _ = _ := by rw [← Real.rpow_add hn.pos]; congr 1; ring

end Diameter250.XIII
