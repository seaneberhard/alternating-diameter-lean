import Improved.Cover

/-!
# Parameters for two-sided decoding

Set the segment and threshold using log m, where m bounds the
number of possible images at a given point. The phase with longer
segments can afford a less restrictive cutoff for the light colours.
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

def quota (n m t : ℕ) := if (t:ℝ)*m ≤ 2*log (m:ℝ)*n then 5 else 3
def lightCap (n m t : ℕ) := 1000000*m / quota n m t

lemma quota_least (n m t : ℕ) : 3 ≤ quota n m t := by unfold quota;split <;> decide

structure Trial (n m t q : ℕ) : Prop where
  room : Room n
  range : Cover.Range n t
  below : log (m:ℝ)*n ≤ (t:ℝ)*m
  above : (t:ℝ)*m ≤ 9*log (n:ℝ)*n
  upperM : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ)
  rare : 1000000000*m ≤ n
  repeats : 100 ≤ q
  lower : log (n:ℝ) ≤ 2*log (m:ℝ)
  upper : 605/100*(q:ℝ) ≤ 199/200*((t:ℝ)*m/n)
  gap : 1200*q ≤ n
  depth : 12*q ≤ start n
  pay : 41/10*((t:ℝ)*m/n) ≤ quota n m t *
    (16/10*((6*q-108:ℕ):ℝ) - 103/100*log m)

lemma Trial.mm (h : Trial n m t q) : 0 < m := by
  by_contra! he
  have l := h.lower
  rw [show m = 0 by omega,Nat.cast_zero,Real.log_zero] at l
  linarith only [h.room.plus,l]

lemma Trial.mn (h : Trial n m t q) : m ≤ n := by have := h.rare;omega

lemma Trial.mp (h : Trial n m t q) : 0 < (m:ℝ) := Nat.cast_pos.mpr h.mm

def signalSize (long : Bool) : ℝ := if long then 8 else 14/10
def qSize (long : Bool) : ℝ := if long then 13/10 else 229/1000

def span (n m : ℕ) (long : Bool) :=
  ⌈signalSize long * log (m:ℝ) * n / m⌉₊

def thresholdCount (m : ℕ) (long : Bool) := ⌈qSize long * log (m:ℝ)⌉₊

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
  have sp : 1 ≤ signalSize long := by cases long <;> norm_num [signalSize]
  have st : 0 < signalSize long := zero_lt_one.trans_le sp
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
      (one_le_mul_of_one_le_of_one_le sp (by linarith : 1 ≤ log (m:ℝ)))).trans lo)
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

lemma trial (hn : Room n) (hm : √(n:ℝ) ≤ (m:ℝ))
    (hmax : (m:ℝ) ≤ (n:ℝ)^(895/1000:ℝ)) (long : Bool) :
    Trial n m (span n m long) (thresholdCount m long) ∧
      quota n m (span n m long) = (if long then 3 else 5) := by
  let t := span n m long
  let q := thresholdCount m long
  obtain ⟨ht,lo,hi⟩ := time hn hm hmax long
  have np := hn.pos
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le (sqrt_pos_of_pos np) hm
  have lm := log_le_log (sqrt_pos_of_pos np) hm
  rw [log_sqrt np.le] at lm
  have ml : 10^20 ≤ log (m:ℝ) := by linarith only [lm,hn.long]
  have ml' : 0 < log (m:ℝ) := by linarith
  have mn := (mul_le_mul_of_nonneg_left hmax (by norm_num : (0:ℝ) ≤ 1000000000)).trans hn.tiny
  have le : log (m:ℝ) ≤ log (n:ℝ) := log_le_log mp (by linarith only [mn,mp])
  have ii : signalSize long * log (m:ℝ) ≤ (t:ℝ)*m/n := (le_div_iff₀ np).mpr lo
  have jj : (t:ℝ)*m/n ≤ (signalSize long+1/1000)*log (m:ℝ) := (div_le_iff₀ np).mpr hi
  have count : quota n m t = (if long then 3 else 5) := by
    unfold quota
    cases long <;> norm_num [signalSize] at ii jj ⊢
    · exact (div_le_iff₀ np).mp (by linarith only [jj,ml])
    exact (lt_div_iff₀ np).mp (by linarith only [ii,ml])
  have ql : qSize long * log (m:ℝ) ≤ (q:ℝ) := Nat.le_ceil _
  have qh : (q:ℝ) ≤ (qSize long+1/10000)*log (m:ℝ) := by
    have a : 0 < qSize long := by cases long <;> norm_num [qSize]
    have u : (q:ℝ) < qSize long * log (m:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [u,ml]
  have qp : 100 ≤ q := by
    suffices (100:ℝ) ≤ (q:ℝ) by exact_mod_cast this
    cases long <;> norm_num [qSize] at ql <;> linarith only [ql,ml]
  have z : (q:ℝ) ≤ 2*log (n:ℝ) := by
    cases long <;> norm_num [qSize] at qh <;> linarith only [qh,le,ml]
  refine ⟨?_,count⟩
  change Trial n m t q
  refine ⟨hn,ht,?_,?_,hmax,by exact_mod_cast mn,qp,by linarith only [lm],?_,?_,?_,?_⟩
  · apply (le_div_iff₀ np).mp
    cases long <;> norm_num [signalSize] at ii <;> linarith only [ml,ii]
  · apply (div_le_iff₀ np).mp
    cases long <;> norm_num [signalSize] at jj <;> linarith only [jj,le,ml]
  · cases long <;> norm_num [signalSize,qSize] at ii qh <;> linarith only [ml,ii,qh]
  · have h : log (n:ℝ)^2 ≤ n := ht.big.trans (Nat.cast_le.mpr ht.le)
    exact_mod_cast (show 1200*(q:ℝ) ≤ n by nlinarith only [h,hn.L,z,hn.plus])
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_trans _ (start_sq n)
    nlinarith only [z,hn.plus,hn.L]
  rw [count,Nat.cast_sub (by omega)]
  cases long <;> norm_num [signalSize,qSize] at jj ql ⊢ <;> linarith only [ml,jj,ql]

end Code
end Diameter250
