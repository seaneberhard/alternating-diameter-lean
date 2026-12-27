import TrimRate
import Improved.Choice

/-! The short trial for small fixed sets. Its rate already holds with
three classes, while the original trial requests four. -/
noncomputable section
open Real Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.TrimTrial
open Diameter250.Code
variable {n m t q : ℕ}

private lemma probe_price {L R : ℝ} {j : ℕ} (lp : 0 < L)
    (avg : 480/1000*L ≤ R) (hj : (j:ℝ)+1 ≤ 3206/10000*L) :
    39/1000*(j:ℝ) + (3/8*(j:ℝ)*(j+1))/R ≤ 93/1000*L := by
  have rp : 0 < R := lt_of_lt_of_le (by positivity) avg
  let J := 3206/10000*L
  have h : (j:ℝ) ≤ J := by unfold J; linarith only [hj]
  rw [← le_sub_iff_add_le',div_le_iff₀ rp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/8))
    hj (by positivity) (by unfold J; positivity)).trans ?_
  have p : 0 ≤ 93/1000*L-39/1000*J := by unfold J; linarith only [lp]
  refine le_trans (b:=(93/1000*L-39/1000*J)*(480/1000*L)) ?_
    (mul_le_mul (by linarith only [h]) avg (by positivity) (by linarith only [h,p]))
  unfold J
  linarith only [sq_nonneg L]

private lemma short_probes (hn : Room n)
    (avg : 480/1000*log (n:ℝ) ≤ (t:ℝ)*m/n)
    (ql : 132/1000*log (n:ℝ) ≤ (q:ℝ))
    (qh : (q:ℝ) ≤ 132/1000*log (n:ℝ)+1) :
    Probes n m t q := by
  have lp := hn.plus
  let j := ⌈3205/10000*log (n:ℝ)⌉₊
  have jl : 3205/10000*log (n:ℝ) ≤ (j:ℝ) := Nat.le_ceil _
  have jt : (j:ℝ) < 3205/10000*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨j,?_,?_,?_,probe_price lp avg ?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith only [jt,ql,hn.long]
  · push_cast
    linarith only [jt,hn.long]
  · linarith only [qh,avg,jl,hn.long]
  linarith only [jt,hn.long]

private lemma short_rate (hn : Room n) (small : log (m:ℝ) ≤ 516/1000*log (n:ℝ))
    (avg : (t:ℝ)*m/n ≤ 481/1000*log (n:ℝ))
    (ql : 132/1000*log (n:ℝ) ≤ (q:ℝ)) (qp : 100 ≤ q) :
    TrimRate.RateAt n m t q 3 := by
  refine ⟨4,by norm_num,?_⟩
  rw [show (1:ℝ)+4=5 by norm_num,Nat.cast_sub (by omega)]
  push_cast
  have b := mul_le_mul_of_nonneg_right Real.log_five_gt_d9.le
    (show 0 ≤ 6*(q:ℝ)-108 by exact sub_nonneg.mpr (by exact_mod_cast (show 108 ≤ 6*q by omega)))
  linarith only [b,avg,ql,small,hn.long]

theorem early (hn : Room n) (hm : √(n:ℝ) ≤ (m:ℝ))
    (hmax : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ))
    (small : log (m:ℝ) ≤ 516/1000*log (n:ℝ)) :
    Trial n m (TrimRate.short n m) (TrimRate.probes n) ∧
    TrimRate.RateAt n m (TrimRate.short n m) (TrimRate.probes n) 3 ∧
    (TrimRate.short n m:ℝ)*m ≤ 481/1000*log (n:ℝ)*n := by
  let t := TrimRate.short n m
  let q := TrimRate.probes n
  have sm := (trial hn hm hmax false).1
  have lg := (trial hn hm hmax true).1
  have np := hn.pos
  have lp := hn.plus
  have mp := sm.mp
  have lm := sm.lower
  have mn : (m:ℝ) ≤ n := Nat.cast_le.mpr sm.mn
  have lo : 480/1000*log (n:ℝ)*n ≤ (t:ℝ)*m := (div_le_iff₀ mp).mp (Nat.le_ceil _)
  have hi : (t:ℝ)*m ≤ 481/1000*log (n:ℝ)*n := by
    have up : (t:ℝ) < 480/1000*log (n:ℝ)*n/m+1 := Nat.ceil_lt_add_one (by positivity)
    have e := (lt_div_iff₀ mp).mp (show (t:ℝ)-1 < 480/1000*log (n:ℝ)*n/m by
      linarith only [up])
    linarith only [e,mn,mul_le_mul_of_nonneg_right hn.long np.le]
  have ii : 480/1000*log (n:ℝ) ≤ (t:ℝ)*m/n := (le_div_iff₀ np).mpr lo
  have jj : (t:ℝ)*m/n ≤ 481/1000*log (n:ℝ) := (div_le_iff₀ np).mpr hi
  have sl : span n m false ≤ t := by
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ mp.le
    apply mul_le_mul_of_nonneg_right _ np.le
    norm_num [signalSize]
    linarith only [small,lp]
  have tl : t ≤ span n m true := by
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ mp.le
    apply mul_le_mul_of_nonneg_right _ np.le
    norm_num [signalSize]
    linarith only [lm,lp]
  have tp := sm.range.pos.trans_le sl
  have ht : Diameter250.Cover.Range n t :=
    ⟨sm.range.big.trans (Nat.cast_le.mpr sl),
      (log_le_log (Nat.cast_pos.mpr tp) (Nat.cast_le.mpr tl)).trans lg.range.small,
      tl.trans lg.range.le,tp⟩
  have ql : 132/1000*log (n:ℝ) ≤ (q:ℝ) := Nat.le_ceil _
  have qh : (q:ℝ) ≤ 132/1000*log (n:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have qp : 100 ≤ q := by
    suffices (100:ℝ) ≤ (q:ℝ) by exact_mod_cast this
    linarith only [ql,hn.long]
  have z : (q:ℝ) ≤ 2*log (n:ℝ) := by linarith only [qh,hn.long]
  have pay := short_rate hn small jj ql qp
  have count : quota n m t = 4 := by
    have e : (t:ℝ)*m ≤ 2*log (m:ℝ)*n := (div_le_iff₀ np).mp (by linarith only [jj,lm,lp])
    simp only [quota,portion,if_pos e,
      if_pos (show log (m:ℝ) ≤ 667/1000*log (n:ℝ) by linarith only [small,lp])]
  refine ⟨?_,pay,hi⟩
  change Trial n m t q
  refine ⟨hn,ht,?_,?_,sm.upperM,hmax,sm.rare,qp,lm,short_probes hn ii ql qh,?_,?_,?_⟩
  · apply (le_div_iff₀ np).mp
    linarith only [small,ii,lp]
  · apply (div_le_iff₀ np).mp
    linarith only [jj,lp]
  · have h : log (n:ℝ)^2 ≤ n := ht.big.trans (Nat.cast_le.mpr ht.le)
    exact_mod_cast (show 1200*(q:ℝ) ≤ n by nlinarith only [h,hn.L,z,hn.plus])
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_trans _ (start_sq n)
    nlinarith only [z,hn.plus,hn.L]
  · obtain ⟨a,ha,h⟩ := pay
    refine ⟨a,ha,?_⟩
    rw [count]
    push_cast at h ⊢
    have hp : 0 ≤ (103/100*a)*((t:ℝ)*m/n) := by positivity
    linarith only [h,hp]

end Diameter250.Faster.Independent.TrimTrial
end
