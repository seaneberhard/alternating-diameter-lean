import Thirteen.Cancel

/-! The tuple count absorbs the cost of the two short root counts. -/
noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.XIII

variable {n k : ℕ} {S : Finset (A n)} {r : ℝ}

theorem level_volume (hn : Room n) (level : Level S r k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) :
    99/100 * (k:ℝ) * log (n:ℝ) ≤ volume S r := by
  have np := hn.pos
  have half : (k:ℝ) ≤ (n:ℝ)/2 := by
    apply small.trans
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow np,
      Real.log_div np.ne' (by norm_num)]
    linarith only [hn.long,log_two_le]
  have left : (n:ℝ) ≤ ((n+1-k:ℕ):ℝ) + k := by
    exact_mod_cast (by omega : n ≤ n+1-k+k)
  have count : ((n:ℝ)/2)^k ≤ ((ball S r).card:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity)
      (show (n:ℝ)/2 ≤ ((n+1-k:ℕ):ℝ) by linarith only [half,left]) k).trans
    exact_mod_cast (Nat.pow_sub_le_descFactorial n k).trans level.card
  have bound := Real.log_le_log (by positivity) count
  rw [Real.log_pow,Real.log_div np.ne' (by norm_num)] at bound
  have per : 99/100 * log (n:ℝ) ≤ log (n:ℝ) - log 2 := by
    linarith only [hn.long,log_two_le]
  unfold volume
  linarith only [bound,mul_le_mul_of_nonneg_left per (Nat.cast_nonneg (α:=ℝ) k)]

private lemma root_overhead (hn : Room n) (hk : start n ≤ k) :
    2 * log (n:ℝ) + 2 * log (rootFactor n:ℝ) ≤ 30 * (k:ℝ) := by
  have l := hn.plus
  have b : (⌈6*log (n:ℝ)⌉₊:ℝ) ≤ 7*log (n:ℝ) := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log (n:ℝ)),hn.long]
  have sqbound := (start_sq n).trans (Nat.cast_le.mpr hk)
  have large : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  unfold rootFactor
  push_cast
  rw [Real.log_pow,Real.log_pow]
  push_cast
  linarith only [sqbound,mul_le_mul_of_nonneg_right b l.le,
    mul_le_mul_of_nonneg_right large l.le]

end Diameter250.XIII
