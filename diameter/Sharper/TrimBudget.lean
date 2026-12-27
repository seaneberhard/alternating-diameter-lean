import TrimRate
import Improved.Choice

/-! The auxiliary degree changes only the choice of integer moduli. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.TrimBudget
open Diameter250.Code
variable {n m b N t q v : ℕ} {a y : ℝ}

lemma fits (hn : Room n) (hv : Room v) (bp : 0 < b) (tp : 0 < t)
    (incl : TrimRate.power n / b ≤ N)
    (fee : (b:ℝ)*t ≤ (n:ℝ)^y)
    (upper : log (v:ℝ) ≤ a*log (n:ℝ)) (price : 1193/1000*a+y ≤ 19699/10000) :
    (v:ℝ)^(1193/1000:ℝ)*t ≤ N := by
  have np := hn.pos
  have vp := hv.pos
  have p : 0 < (b:ℝ) := Nat.cast_pos.mpr bp
  have s : 0 < (t:ℝ) := Nat.cast_pos.mpr tp
  let x := (v:ℝ)^(1193/1000:ℝ)*t
  have low : 1 ≤ x := one_le_mul_of_one_le_of_one_le
    (one_le_rpow hv.one.le (by norm_num)) (Nat.one_le_cast.mpr tp)
  have base : x*b ≤ (n:ℝ)^(19699/10000:ℝ) := by
    have logfee := log_le_log (mul_pos p s) fee
    rw [log_mul p.ne' s.ne',log_rpow np] at logfee
    unfold x
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) p.ne',
      log_mul (by positivity) s.ne',log_rpow vp,log_rpow np]
    linarith only [upper,logfee,mul_le_mul_of_nonneg_right price hn.plus.le]
  have mult : (2:ℝ) ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have c : ⌈x⌉₊ ≤ N := by
    apply le_trans _ incl
    rw [Nat.le_div_iff_mul_le bp,TrimRate.power,Nat.le_floor_iff (by positivity)]
    push_cast
    apply le_trans _ (hn.power (x:=19699/10000) (by norm_num))
    have r : (⌈x⌉₊:ℝ) ≤ 2*x := by
      linarith only [low,Nat.ceil_lt_add_one (zero_le_one.trans low)]
    apply (mul_le_mul_of_nonneg_right r p.le).trans
    rw [mul_assoc]
    exact mul_le_mul mult base (mul_nonneg (zero_le_one.trans low) p.le) (by positivity)
  exact (Nat.le_ceil x).trans (Nat.cast_le.mpr c)

lemma time_log (sc : Trial n m t q) :
    1 + log (t:ℝ) ≤ 10001/10000*log (n:ℝ) - log (m:ℝ) := by
  have hn := sc.room
  have np := hn.pos
  have tp := Nat.cast_pos (α:=ℝ) |>.mpr sc.range.pos
  have lp := hn.plus
  have z := log_le_log (mul_pos tp sc.mp) sc.above
  rw [log_mul tp.ne' sc.mp.ne',log_mul (by positivity) np.ne',log_mul (by norm_num) lp.ne'] at z
  linarith only [z,hn.long,hn.logs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]

lemma window (sc : Trial n m t q) (hv : Room v)
    (top : log (v:ℝ) ≤ 2*log (n:ℝ))
    (small : log (t:ℝ) ≤ 51/100*log (v:ℝ)) : Cover.Range v t := by
  have hn := sc.room
  have lp := hn.plus
  have up := hn.power (x:=804/1000) (y:=1) (by norm_num)
  rw [rpow_one] at up
  have mult : (2*log (n:ℝ))^2 ≤ log (n:ℝ)^10 := by
    have u : 4 ≤ log (n:ℝ)^8 := (show 4 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (log (n:ℝ)))]
  refine ⟨?_,small,?_,sc.range.pos⟩
  · apply le_of_mul_le_mul_right _ sc.mp
    have two : 1 ≤ 2/3*log (m:ℝ) := by linarith only [sc.lower,hn.long]
    refine (mul_le_mul ((pow_le_pow_left₀ hv.plus.le top 2).trans mult) sc.high
      sc.mp.le (by positivity)).trans (up.trans ?_)
    exact (le_mul_of_one_le_left hn.pos.le two).trans sc.below
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [← log_le_log_iff (Nat.cast_pos.mpr sc.range.pos) hv.pos]
  linarith only [small,hv.plus]

end Diameter250.Faster.Independent.TrimBudget
end
