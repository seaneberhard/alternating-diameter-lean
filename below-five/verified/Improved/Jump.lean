import Improved.Scale
import GroupDiameter.Threshold

/-!
# Rounding the jump from 255 to 256 powers

The test level is a multiple of 256, for the trace comparison on a
single block. We round up twice and retain the stated logarithmic gain.
-/
noncomputable section
open Real GroupDiameter
namespace Diameter250.Fast

variable {n t v h : ℕ}

def Ready (n t : ℕ) := log (n:ℝ) / 10^11 ≤ log (t:ℝ)

structure Jump (n t v h : ℕ) : Prop where
  up : t < v
  gap : (v:ℝ) + t / 10^18 ≤ 256*h
  size : 128000*h ≤ 501*t
  cost : 2 * (↑(256*h-t) : ℝ) * log n ≤ (9999/10000:ℝ) * log t * h
  progress : log (log t) + 195 / (100000 * log (n:ℝ)) ≤ log (log v)

lemma Jump.le (step : Jump n t v h) : v ≤ 256*h := by
  have r : (v:ℝ) ≤ 256*h := by linarith only [step.gap, Nat.cast_nonneg (α:=ℝ) t]
  exact_mod_cast r

lemma room_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    10^25 * log (n:ℝ) ≤ (t:ℝ)^(1/10000:ℝ) := by
  have l := hn.plus
  have hp := past.t_pos
  apply le_trans (b := log (n:ℝ)^2)
  · linarith only [mul_le_mul_of_nonneg_right hn.long l.le,l]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
  unfold Ready at ready
  push_cast
  linarith only [ready,hn.logs,hn.ll]

lemma ample (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    10^25 * log (n:ℝ) ≤ (t:ℝ) := by
  have x : (1:ℝ) ≤ t := Nat.one_le_cast.mpr (le_trans (by decide) past.two_le)
  exact (room_power hn past ready).trans (by
    simpa only [Real.rpow_one] using
      (rpow_le_rpow_of_exponent_le x (by norm_num : (1:ℝ)/10000 ≤ 1)))

lemma log_step {x y b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ (1-b)*y) : log x + b ≤ log y := by
  have w := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [inv_div, Real.log_div hy.ne' hx.ne'] at w
  linarith only [w, (div_le_iff₀ hy).mpr h]

lemma progress {L X V : ℝ} (hl : 10000 ≤ L) (hx : 0 < X)
    (hv : X + 1951/1000000*(X/L) ≤ V) :
    log X + 195/(100000*L) ≤ log V := by
  have l : 0 < L := by linarith
  have v : 0 < V := lt_of_lt_of_le (by positivity) hv
  apply log_step hx v
  have sign : 0 ≤ 1 - 195/(100000*L) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith only [hl]))
  apply le_trans _ (mul_le_mul_of_nonneg_left hv sign)
  field_simp
  linarith only [hl, hx, mul_le_mul_of_nonneg_right hl hx.le]

/-- The gain from one extra power is measured at an auxiliary level 256h. It
is used only to control the high levels. -/
theorem exists_jump (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    ∃ v h, Jump n t v h := by
  let x := log (t:ℝ)/log (n:ℝ)
  have l := hn.plus
  have tp := past.t_pos
  have xlo : 1/10^11 ≤ x := by
    apply (le_div_iff₀ l).mpr
    unfold Ready at ready
    linarith only [ready]
  have xhi : x ≤ 1 := (div_le_one l).mpr past.log_le
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) xlo
  have many : (10:ℝ)^23 ≤ t := by linarith only [ample hn past ready, hn.L]
  let b := 1951/1000000*x
  have bp : 0 < b := by unfold b; positivity
  have good : 0 < 1-b := by unfold b; linarith only [xhi]
  let v : ℕ := ⌈t/(1-b)⌉₊
  have vlo : (t:ℝ) ≤ (1-b)*v := (div_le_iff₀' good).mp (Nat.le_ceil _)
  have vp : 0 < (v:ℝ) := pos_of_mul_pos_right (tp.trans_le vlo) good.le
  have vhi : (v:ℝ) - t ≤ 1951/1000000*x*v + 1 := by
    have c := Nat.ceil_lt_add_one (show 0 ≤ t/(1-b) by positivity)
    change (v:ℝ) < _ at c
    have d := mul_lt_mul_of_pos_right c good
    rw [add_mul,div_mul_cancel₀ _ good.ne'] at d
    change (v:ℝ)-t ≤ b*v+1
    linarith only [d,bp]
  have tv : t < v := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [vlo,mul_pos bp vp]
  let h : ℕ := ⌈((v:ℝ)+t/10^18)/256⌉₊
  have gap : (v:ℝ) + t/10^18 ≤ 256*h :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 256)).mp (Nat.le_ceil _)
  have hi : 256*(h:ℝ) ≤ (v:ℝ)+t/10^18+256 := by
    have c : (h:ℝ) < ((v:ℝ)+t/10^18)/256+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [c]
  have v2 : (v:ℝ) ≤ 256*h := by linarith only [gap,tp]
  have th : (t:ℝ) ≤ 256*h := (Nat.cast_le.mpr tv.le).trans v2
  have step : 256*(h:ℝ)-t ≤ 1952/1000000 * x * (256*h) := by
    linarith only [hi,vhi,mul_le_mul_of_nonneg_left v2 xp.le,
      mul_le_mul_of_nonneg_right xlo (show (0:ℝ) ≤ 256*h by positivity), th, many]
  have size : 128000*h ≤ 501*t := by
    have z := mul_le_mul_of_nonneg_right xhi (Nat.cast_nonneg (α:=ℝ) h)
    have u : 128000*(h:ℝ) ≤ 501*t := by linarith only [z,step,Nat.cast_nonneg (α:=ℝ) h]
    exact_mod_cast u
  refine ⟨v,h,tv,gap,size,?_,?_⟩
  · have nat : t ≤ 256*h := by exact_mod_cast th
    rw [Nat.cast_sub nat,Nat.cast_mul,Nat.cast_ofNat]
    have e : x*log (n:ℝ) = log (t:ℝ) := div_mul_cancel₀ _ l.ne'
    have a := mul_le_mul_of_nonneg_right step l.le
    rw [← e]
    linarith only [a,mul_nonneg (mul_nonneg xp.le l.le) (Nat.cast_nonneg (α:=ℝ) h)]
  exact progress hn.L (zero_lt_one.trans_le past.one_le_log_t) (log_step tp vp vlo)

end Diameter250.Fast
