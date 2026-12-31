import Improved.Cover

/-!
# Parameters for two-sided decoding

The number of hits has mean R=tm/n. In the short trial we pay
for samples with more hits by biasing by an ordered j-tuple. The
long trial needs no bias and can use the weaker light-colour cap.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250
variable {n m t q N : ℕ} {w : A n}

lemma Room.huge (hn : Room n) : 10^60 ≤ (n:ℝ) := by
  linarith only [hn.long,Real.log_le_sub_one_of_pos hn.pos]

lemma Room.tiny (hn : Room n) : 1000000000*(n:ℝ)^(895/1000:ℝ) ≤ (n:ℝ) := by
  apply le_trans _ (hn.power (x:=895/1000) (y:=1) (by norm_num) |>.trans (rpow_one _).le)
  apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hn.pos _).le
  exact le_trans (by linarith only [hn.long]) (le_self_pow₀ (by linarith only [hn.L]) (by decide))

namespace Code

def portion (n m : ℕ) : ℕ := if log (m:ℝ) ≤ 667/1000*log (n:ℝ) then 4 else 5

def quota (n m t : ℕ) := if (t:ℝ)*m ≤ 2*log (m:ℝ)*n then portion n m else 2
def lightCap (n m t : ℕ) := 1000000*m / quota n m t

lemma quota_least (n m t : ℕ) : 2 ≤ quota n m t := by
  unfold quota portion
  split_ifs <;> decide

def Probes (n m t q : ℕ) : Prop :=
    ∃ j : ℕ, j+2 ≤ 12*q ∧ ((j+2:ℕ):ℝ) ≤ log n ∧
      605/100*(q:ℝ) ≤ (j:ℝ)+999/1000*((t:ℝ)*m/n) ∧
      39/1000*(j:ℝ) + (3/8*(j:ℝ)*(j+1))/((t:ℝ)*m/n) ≤ 93/1000*log n

def Rate (n m t q : ℕ) : Prop :=
    ∃ a : ℝ, 0 ≤ a ∧ (103/100*a)*((t:ℝ)*m/n) ≤ quota n m t *
      (log (1+a)*((6*q-108:ℕ):ℝ) - log m - 98/1000*log n)

structure Trial (n m t q : ℕ) : Prop where
  room : Room n
  range : Cover.Range n t
  below : 2/3*log (m:ℝ)*n ≤ (t:ℝ)*m
  above : (t:ℝ)*m ≤ 9*log (n:ℝ)*n
  upperM : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ)
  high : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)
  rare : 1000000000*m ≤ n
  repeats : 100 ≤ q
  lower : log (n:ℝ) ≤ 2*log (m:ℝ)
  upper : Probes n m t q
  gap : 1200*q ≤ n
  depth : 12*q ≤ start n
  pay : Rate n m t q

lemma Trial.mm (h : Trial n m t q) : 0 < m := by
  by_contra! he
  have l := h.lower
  rw [show m = 0 by omega,Nat.cast_zero,Real.log_zero] at l
  linarith only [h.room.plus,l]

lemma Trial.mn (h : Trial n m t q) : m ≤ n := by have := h.rare;omega

lemma Trial.mp (h : Trial n m t q) : 0 < (m:ℝ) := Nat.cast_pos.mpr h.mm

def signalSize (long : Bool) : ℝ := if long then 8 else 688/1000

def meanCut (n m : ℕ) (long : Bool) : ℝ :=
  if long then 13/10*log (m:ℝ) else (160/1000*log (n:ℝ)+900/1000*log (m:ℝ))/6

def span (n m : ℕ) (long : Bool) :=
  ⌈signalSize long * log (m:ℝ) * n / m⌉₊

def thresholdCount (n m : ℕ) (long : Bool) := ⌈meanCut n m long⌉₊

lemma time (hn : Room n) (hm : √(n:ℝ) ≤ (m:ℝ))
    (hmax : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ)) (long : Bool) :
    let t := span n m long
    Cover.Range n t ∧ signalSize long * log (m:ℝ) * n ≤ (t:ℝ)*m ∧
      (t:ℝ)*m ≤ (signalSize long+1/1000)*log (m:ℝ)*n := by
  intro t
  have np := hn.pos
  have lp := hn.plus
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (sqrt_pos_of_pos np) hm
  have lm := log_le_log (sqrt_pos_of_pos np) hm
  rw [log_sqrt np.le] at lm
  have ml : 10000 ≤ log (m:ℝ) := by linarith only [lm,hn.long]
  have ml' : 0 < log (m:ℝ) := by linarith
  have sp : 2/3 ≤ signalSize long := by cases long <;> norm_num [signalSize]
  have st : 0 < signalSize long := by linarith only [sp]
  have tp : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have tr : 0 < (t:ℝ) := Nat.cast_pos.mpr tp
  have lo : signalSize long * log (m:ℝ)*n ≤ (t:ℝ)*m :=
    (div_le_iff₀ mp).mp (Nat.le_ceil _)
  have mn : (m:ℝ) ≤ n := hmax.trans ((rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (895:ℝ)/1000 ≤ 1)).trans (rpow_one _).le)
  have hi : (t:ℝ)*m ≤ (signalSize long+1/1000)*log (m:ℝ)*n := by
    have up : (t:ℝ) < signalSize long * log (m:ℝ)*n/m+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [(lt_div_iff₀ mp).mp (show (t:ℝ)-1 < signalSize long*log (m:ℝ)*n/m by
      linarith only [up]),mn,mul_le_mul_of_nonneg_right ml np.le,np]
  have low : log (n:ℝ)^2 ≤ t := by
    apply le_of_mul_le_mul_right _ mp
    have v := hn.power (x:=895/1000) (y:=1) (by norm_num)
    rw [rpow_one] at v
    apply le_trans (mul_le_mul
      (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : (2:ℕ) ≤ 10)) hmax
      mp.le (by positivity))
    exact v.trans ((le_mul_of_one_le_left np.le
      (by nlinarith only [sp,ml])).trans lo)
  have hig : log (t:ℝ) ≤ 51/100 * log (n:ℝ) := by
    have e : (signalSize long+1/1000)*log (m:ℝ)*n ≤ 9*log (n:ℝ)*n :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by cases long <;> norm_num [signalSize])
        (log_le_log mp mn) ml'.le (by norm_num)) np.le
    have v := Real.log_le_log (by positivity)
      ((mul_le_mul_of_nonneg_left hm tr.le).trans (hi.trans e))
    rw [log_mul tr.ne' (by positivity),log_sqrt np.le,log_mul (by positivity) np.ne',
      log_mul (by norm_num) lp.ne'] at v
    linarith only [v,hn.long,hn.logs,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]
  have le : t ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← log_le_log_iff tr np]
    linarith only [hig,lp]
  exact ⟨⟨low,hig,le,tp⟩,lo,hi⟩

lemma log_six : (179:ℝ)/100 ≤ log 6 := by
  rw [show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith only [log_three_gt_d9,log_two_gt_d9]

lemma probe_cost {M L R : ℝ} {j : ℕ} (lp : 0 < L) (mp : 0 < M)
    (lo : L/2 ≤ M) (hi : M ≤ 804/1000*L) (avg : 688/1000*M ≤ R)
    (hj : (j:ℝ)+1 ≤ 1616/10000*L+221/1000*M) :
    39/1000*(j:ℝ) + (3/8*(j:ℝ)*(j+1))/R ≤ 93/1000*L := by
  have rp : 0 < R := lt_of_lt_of_le (by positivity) avg
  let J := 1616/10000*L+221/1000*M
  have h : (j:ℝ) ≤ J := by unfold J; linarith only [hj]
  rw [← le_sub_iff_add_le',div_le_iff₀ rp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/8))
    hj (by positivity) (by unfold J;positivity)).trans ?_
  have p : 0 ≤ 93/1000*L-39/1000*J := by unfold J;linarith only [hi,lp]
  refine le_trans (b:=(93/1000*L-39/1000*J)*(688/1000*M)) ?_
    (mul_le_mul (by linarith only [h]) avg (by positivity)
      (by linarith only [h,p]))
  unfold J
  linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left lo lp.le,sq_nonneg L,mul_nonneg lp.le mp.le]

lemma probes (hn : Room n) (long : Bool) (lo : log (n:ℝ)/2 ≤ log (m:ℝ))
    (hi : log (m:ℝ) ≤ 804/1000*log (n:ℝ))
    (avg : signalSize long*log (m:ℝ) ≤ (t:ℝ)*m/n)
    (ql : meanCut n m long ≤ (q:ℝ)) (qh : (q:ℝ) ≤ meanCut n m long+1) :
    Probes n m t q := by
  have lp := hn.plus
  have mp : 0 < log (m:ℝ) := by linarith
  cases long <;> norm_num [signalSize,meanCut] at avg ql qh
  · let j := ⌈1615/10000*log (n:ℝ)+221/1000*log (m:ℝ)⌉₊
    have jl : 1615/10000*log (n:ℝ)+221/1000*log (m:ℝ) ≤ (j:ℝ) := Nat.le_ceil _
    have jt : (j:ℝ) < 1615/10000*log (n:ℝ)+221/1000*log (m:ℝ)+1 :=
      Nat.ceil_lt_add_one (by positivity)
    refine ⟨j,?_,?_,?_,probe_cost lp mp lo hi (by linarith only [avg]) ?_⟩
    · apply Nat.cast_le (α:=ℝ) |>.mp
      push_cast
      linarith only [jt,ql,hn.long,mp]
    · push_cast
      linarith only [jt,hi,hn.long]
    · linarith only [qh,avg,jl,mp,hn.long]
    linarith only [jt,hn.long]
  refine ⟨0,?_,?_,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith only [lo,ql,hn.long]
  · norm_num
    linarith only [hn.long]
  · push_cast
    linarith only [avg,qh,lo,hn.long]
  simp only [Nat.cast_zero,mul_zero,zero_mul,zero_div,add_zero]
  positivity

lemma rate (hn : Room n) (long : Bool) (lo : log (n:ℝ)/2 ≤ log (m:ℝ))
    (hi : log (m:ℝ) ≤ 804/1000*log (n:ℝ))
    (count : quota n m t = (if long then 2 else portion n m))
    (avg : (t:ℝ)*m/n ≤ (signalSize long+1/1000)*log (m:ℝ))
    (ql : meanCut n m long ≤ (q:ℝ)) (qp : 100 ≤ q) :
    Rate n m t q := by
  unfold Rate
  rw [count,Nat.cast_sub (by omega)]
  cases long <;> norm_num [signalSize,meanCut] at avg ql ⊢
  · refine ⟨5,by norm_num,?_⟩
    rw [show (1:ℝ)+5=6 by norm_num]
    have b := mul_le_mul_of_nonneg_right log_six
      (show 0 ≤ 6*(q:ℝ)-108 by exact sub_nonneg.mpr (by exact_mod_cast (show 108 ≤ 6*q by omega)))
    unfold portion
    split <;> rename_i hh <;> push_cast <;> linarith only [hh,hi,lo,b,avg,ql,hn.long]
  refine ⟨1,by norm_num,?_⟩
  rw [show (1:ℝ)+1=2 by norm_num]
  have b := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
    (show 0 ≤ 6*(q:ℝ)-108 by exact sub_nonneg.mpr (by exact_mod_cast (show 108 ≤ 6*q by omega)))
  linarith only [b,avg,ql,lo,hn.long]

lemma trial (hn : Room n) (hm : √(n:ℝ) ≤ (m:ℝ))
    (hmax : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) (long : Bool) :
    Trial n m (span n m long) (thresholdCount n m long) ∧
      quota n m (span n m long) = (if long then 2 else portion n m) := by
  let t := span n m long
  let q := thresholdCount n m long
  have hhi : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ) :=
    hmax.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  obtain ⟨ht,lo,hi⟩ := time hn hm hhi long
  have np := hn.pos
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (sqrt_pos_of_pos np) hm
  have lm := log_le_log (sqrt_pos_of_pos np) hm
  rw [log_sqrt np.le] at lm
  have ml : 10^20 ≤ log (m:ℝ) := by linarith only [lm,hn.long]
  have ml' : 0 < log (m:ℝ) := by linarith
  have mn := (mul_le_mul_of_nonneg_left hhi (by norm_num : (0:ℝ) ≤ 1000000000)).trans hn.tiny
  have le : log (m:ℝ) ≤ log (n:ℝ) := log_le_log mp (by linarith only [mn,mp])
  have ii : signalSize long * log (m:ℝ) ≤ (t:ℝ)*m/n := (le_div_iff₀ np).mpr lo
  have jj : (t:ℝ)*m/n ≤ (signalSize long+1/1000)*log (m:ℝ) := (div_le_iff₀ np).mpr hi
  have high := log_le_log mp hmax
  rw [log_rpow np] at high
  have count : quota n m t = (if long then 2 else portion n m) := by
    unfold quota
    cases long
    · rw [ite_eq_left]
      · rfl
      apply (div_le_iff₀ np).mp
      norm_num [signalSize] at jj
      linarith only [jj,ml]
    rw [ite_eq_right]
    · rfl
    apply not_le.mpr
    apply (lt_div_iff₀ np).mp
    norm_num [signalSize] at ii
    linarith only [ii,ml]
  have ql : meanCut n m long ≤ (q:ℝ) := Nat.le_ceil _
  have qh : (q:ℝ) ≤ meanCut n m long+1 := by
    apply (Nat.ceil_lt_add_one _).le
    have := hn.plus
    cases long <;> norm_num [meanCut] <;> positivity
  have qp : 100 ≤ q := by
    suffices (100:ℝ) ≤ (q:ℝ) by exact_mod_cast this
    cases long <;> norm_num [meanCut] at ql <;> linarith only [ql,ml,hn.long]
  have z : (q:ℝ) ≤ 2*log (n:ℝ) := by
    cases long <;> norm_num [meanCut] at qh <;> linarith only [qh,le,ml]
  refine ⟨?_,count⟩
  change Trial n m t q
  refine ⟨hn,ht,?_,?_,hhi,hmax,by exact_mod_cast mn,qp,by linarith only [lm],
    probes hn long lm high ii ql qh,?_,?_,rate hn long lm high count jj ql qp⟩
  · apply (le_div_iff₀ np).mp
    cases long <;> norm_num [signalSize] at ii <;> linarith only [ml,ii]
  · apply (div_le_iff₀ np).mp
    cases long <;> norm_num [signalSize] at jj <;> linarith only [jj,le,ml]
  · have h : log (n:ℝ)^2 ≤ n := ht.big.trans (Nat.cast_le.mpr ht.le)
    exact_mod_cast (show 1200*(q:ℝ) ≤ n by nlinarith only [h,hn.L,z,hn.plus])
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_trans _ (start_sq n)
    nlinarith only [z,hn.plus,hn.L]

end Code
end Diameter250
