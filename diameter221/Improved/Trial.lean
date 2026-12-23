import Improved.Cover

/-!
# Parameters for two-sided decoding

The expected number of marked positions on a segment is close to
2.45 log n.  The detection threshold is approximately 2.16 log n.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250
variable {n m t q N : ℕ} {w : A n}

lemma Room.huge (hn : Room n) : 10^60 ≤ (n:ℝ) := by
  linarith only [hn.long,Real.log_le_sub_one_of_pos hn.pos]

lemma Room.tiny (hn : Room n) : 1000000*(n:ℝ)^(895/1000:ℝ) ≤ (n:ℝ) := by
  apply le_trans _ (hn.power (x:=895/1000) (y:=1) (by norm_num) |>.trans (rpow_one _).le)
  apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hn.pos _).le
  exact le_trans (by linarith only [hn.long]) (le_self_pow₀ (by linarith only [hn.L]) (by decide))

namespace Code

structure Trial (n m t q : ℕ) : Prop where
  room : Room n
  range : Cover.Range n t
  below : 49/20*log (n:ℝ)*n ≤ (t:ℝ)*m
  above : (t:ℝ)*m ≤ 5/2*log (n:ℝ)*n
  rare : 1000000*m ≤ n
  repeats : 100 ≤ q
  lower : 7/10*log (n:ℝ) ≤ ((2*q-4:ℕ):ℝ)
  upper : (q:ℝ) ≤ 361/1000*log (n:ℝ)
  gap : 400*q ≤ n
  depth : 4*q ≤ start n

lemma time (hn : Room n) (hm : √(n:ℝ) ≤ (m:ℝ))
    (hmax : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ)) :
    ∃ t, Cover.Range n t ∧ 49/20*log (n:ℝ)*n ≤ (t:ℝ)*m ∧
      (t:ℝ)*m ≤ 5/2*log (n:ℝ)*n := by
  have np := hn.pos
  have lp := hn.plus
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (sqrt_pos_of_pos np) hm
  let t := ⌈49/20*log (n:ℝ)*n/m⌉₊
  have tp : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have tr : 0 < (t:ℝ) := Nat.cast_pos.mpr tp
  have lo : 49/20*log (n:ℝ)*n ≤ (t:ℝ)*m := (div_le_iff₀ mp).mp (Nat.le_ceil _)
  have hi : (t:ℝ)*m ≤ 5/2*log (n:ℝ)*n := by
    have up : (t:ℝ) < 49/20*log (n:ℝ)*n/m + 1 := Nat.ceil_lt_add_one (by positivity)
    have mn : (m:ℝ) ≤ n := hmax.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (895:ℝ)/1000 ≤ 1)).trans (rpow_one _).le)
    linarith only [(lt_div_iff₀ mp).mp (show (t:ℝ)-1 < 49/20*log (n:ℝ)*n/m by linarith only [up]),
      mn, mul_le_mul_of_nonneg_right hn.L np.le, np]
  have low : log (n:ℝ)^2 ≤ t := by
    apply le_of_mul_le_mul_right _ mp
    have v := hn.power (x:=895/1000) (y:=1) (by norm_num)
    rw [rpow_one] at v
    apply le_trans (mul_le_mul
      (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : (2:ℕ) ≤ 10)) hmax
      mp.le (by positivity))
    exact v.trans ((by linarith only [np,mul_le_mul_of_nonneg_right hn.L np.le] :
      (n:ℝ) ≤ 49/20*log (n:ℝ)*n).trans lo)
  have hig : log (t:ℝ) ≤ 51/100 * log (n:ℝ) := by
    have v := Real.log_le_log (by positivity)
      ((mul_le_mul_of_nonneg_left hm tr.le).trans hi)
    rw [log_mul tr.ne' (by positivity),log_sqrt np.le,log_mul (by positivity) np.ne',
      log_mul (by norm_num) lp.ne'] at v
    linarith only [v,hn.long,hn.logs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/2)]
  have le : t ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← log_le_log_iff tr np]
    linarith only [hig,lp]
  exact ⟨t,⟨low,hig,le,tp⟩,lo,hi⟩

theorem trial (hn : Room n) (hm : √(n:ℝ) ≤ (m:ℝ))
    (hmax : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ)) : ∃ t q, Trial n m t q := by
  obtain ⟨t,ht,lo,hi⟩ := time hn hm hmax
  let q := ⌈36/100*log (n:ℝ)⌉₊
  have lp := hn.plus
  have ql : 36/100*log (n:ℝ) ≤ (q:ℝ) := Nat.le_ceil _
  have qh : (q:ℝ) ≤ 361/1000*log (n:ℝ) := by
    have u : (q:ℝ) < 36/100*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [u,hn.L]
  have qp : 100 ≤ q := by exact_mod_cast (show (100:ℝ) ≤ q by linarith only [ql,hn.L])
  have mn : 1000000*(m:ℝ) ≤ n := (mul_le_mul_of_nonneg_left hmax (by norm_num)).trans hn.tiny
  refine ⟨t,q,hn,ht,lo,hi,by exact_mod_cast mn,qp,?_,qh,?_,?_⟩
  · rw [Nat.cast_sub (by omega)]
    push_cast
    linarith only [ql,hn.L]
  · have h : log (n:ℝ)^2 ≤ n := ht.big.trans (Nat.cast_le.mpr ht.le)
    exact_mod_cast (show 400*(q:ℝ) ≤ n by nlinarith only [h,hn.L,qh,lp])
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    nlinarith only [pow_le_pow_right₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
      (by decide : (2:ℕ) ≤ 4),qh,lp,hn.L]

lemma few_short (h : Trial n m t q) (f : Family w N m) (hN : n^50 ≤ N) :
    5*(shortCycles w t).card ≤ 4*n := by
  obtain ⟨U,hU,hu,hc⟩ := Cover.cover h.room h.range
  have hs : shortCycles w t ⊆ U.biUnion fun b => fixed (w^b) := by
    intro x hx
    obtain ⟨a,ha,div⟩ := hc _ (period_pos w x) (le_of_lt (mem_filter.mp hx).2)
    exact mem_biUnion.mpr ⟨a,ha,mem_fixed.mpr (period_dvd.mpr div)⟩
  have hd : (shortCycles w t).card ≤ U.card * m := by
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using Finset.sum_le_sum (s:=U)
      (fun a ha => f.maximum a (hu a ha).1 ((hu a ha).2.trans hN))
  have hl := h.room.plus
  have hb : ((shortCycles w t).card:ℝ) ≤ (U.card:ℝ)*m := by exact_mod_cast hd
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg (α:=ℝ) m), h.above,
    mul_le_mul_of_nonneg_left hb hl.le, mul_pos hl h.room.pos]

end Code
end Diameter250
