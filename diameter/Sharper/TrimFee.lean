import TrimPalette
import TrimRate
import Improved.Choice

/-!
# Power bounds for the reduced period classes

The estimate on the preliminary power saves two factors of m in the
cost of covering the short periods. The three ranges use three, four
and five periods respectively.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.TrimFee
open Diameter250.Code
variable {n m b t q N : ℕ} {u : A n}
variable (g : Reduced u b) (f : Palette (u^b) N m) (hn : Room n)
  (tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ))

include g f hn tight in
theorem long_cut (incl : TrimRate.power n/b ≤ N) : (m/b+1)^2 ≤ N := by
  by_cases e : b ≤ m
  · apply le_trans _ incl
    rw [Nat.le_div_iff_mul_le g.pos]
    have step : (m/b+1)*b ≤ 2*m := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self m b
      omega
    apply le_trans _ (show (2*m)^2 ≤ TrimRate.power n from ?_)
    · apply le_trans _ (Nat.pow_le_pow_left step 2)
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (le_self_pow₀ g.pos (by decide))
    rw [TrimRate.power,Nat.le_floor_iff (by positivity)]
    push_cast
    rw [mul_pow]
    have hp : (2:ℝ)^2 ≤ log (n:ℝ)^10 :=
      le_trans (by linarith only [hn.long])
        (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (10:ℕ) ≠ 0))
    apply (mul_le_mul hp (pow_le_pow_left₀ (by positivity) tight 2)
      (by positivity) (by positivity)).trans
    rw [←rpow_mul_natCast hn.pos.le]
    exact hn.power (by norm_num)
  rw [Nat.div_eq_of_lt (lt_of_not_ge e),zero_add,one_pow]
  have := f.enough
  have := g.pos
  have := g.top
  omega

include g f hn in
private theorem log_bounds (sc : Trial n m t q) :
    log (b:ℝ) + log (t:ℝ) ≤ log (m:ℝ) + 1/10000*log (n:ℝ) ∧
    log (t:ℝ) + log (m:ℝ) ≤ 10001/10000*log (n:ℝ) := by
  have np := hn.pos
  have mp := sc.mp
  have lp := hn.plus
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr g.pos
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr sc.range.pos
  have near : (b:ℝ)*t ≤ 18*log (n:ℝ)*m := by
    apply le_of_mul_le_mul_right _ mp
    apply le_trans (b:=(b:ℝ)*(9*log n*n)) (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left sc.above (by positivity))
    have a : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast TrimPalette.joint g f
    linarith only [mul_le_mul_of_nonneg_left a lp.le]
  have first := log_le_log (by positivity) near
  have second := log_le_log (by positivity) sc.above
  rw [log_mul bp.ne' tp.ne',log_mul (by positivity) mp.ne',
    log_mul (by norm_num) lp.ne'] at first
  rw [log_mul tp.ne' mp.ne',log_mul (by positivity) np.ne',
    log_mul (by norm_num) lp.ne'] at second
  exact ⟨by linarith only [first,hn.long,hn.logs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)],
    by linarith only [second,hn.long,hn.logs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]⟩

include g f hn tight in
theorem fee (incl : TrimRate.power n/b ≤ N) (sc : Trial n m t q) :
    (b:ℝ)*t ≤ (n:ℝ)^(805/1000:ℝ) ∧ t^3 ≤ N ∧
    (516/1000*log (n:ℝ) ≤ log (m:ℝ) → t^4 ≤ N) ∧
    (677/1000*log (n:ℝ) ≤ log (m:ℝ) → t^5 ≤ N) := by
  have np := hn.pos
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr g.pos
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr sc.range.pos
  obtain ⟨near,up⟩ := log_bounds g f hn sc
  have cut (k : ℕ) (h : (k:ℝ) * log (t:ℝ) + log (b:ℝ) ≤ 197/100 * log (n:ℝ)) :
      t^k ≤ N := by
    apply le_trans _ incl
    rw [Nat.le_div_iff_mul_le g.pos,TrimRate.power,Nat.le_floor_iff (by positivity)]
    push_cast
    rw [←log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) bp.ne',log_pow,log_rpow hn.pos]
    exact h
  refine ⟨?_,cut 3 ?_,fun low => cut 4 ?_,fun low => cut 5 ?_⟩
  · have a := log_le_log sc.mp tight
    rw [log_rpow hn.pos] at a
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul bp.ne' tp.ne',log_rpow hn.pos]
    linarith only [near,a,hn.plus]
  · push_cast
    linarith only [near,up,sc.lower,hn.plus]
  · push_cast
    linarith only [near,up,low,hn.plus]
  · push_cast
    linarith only [near,up,low,hn.plus]

include g f hn in
private theorem small_fee (sc : Trial n m t q) {a c : ℝ}
    (small : log (m:ℝ) ≤ a*log (n:ℝ)) (slack : a+1/10000 ≤ c) :
    (b:ℝ)*t ≤ (n:ℝ)^c := by
  have np := hn.pos
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr g.pos
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr sc.range.pos
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul bp.ne' tp.ne',log_rpow hn.pos]
  linarith only [(log_bounds g f hn sc).1,small,
    mul_le_mul_of_nonneg_right slack hn.plus.le]

include g f hn in
theorem early (_tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ))
    (sc : Trial n m t q) (small : log (m:ℝ) ≤ 516/1000*log (n:ℝ)) :
    (b:ℝ)*t ≤ (n:ℝ)^(517/1000:ℝ) :=
  small_fee g f hn sc small (by norm_num)

include g f hn in
theorem middle (_tight : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ))
    (sc : Trial n m t q) (small : log (m:ℝ) ≤ 775/1000*log (n:ℝ)) :
    (b:ℝ)*t ≤ (n:ℝ)^(776/1000:ℝ) :=
  small_fee g f hn sc small (by norm_num)


end Diameter250.Faster.Independent.TrimFee
end
