import SharpStep

noncomputable section
open Real GroupDiameter
namespace Diameter250.Faster.Independent.SharpClimb

variable {n t : ℕ}

/-- Round the next tuple level and the auxiliary block size while preserving the gain. -/
theorem exists_jump (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    ∃ v h, Jump n t v h := by
  let x := log (t:ℝ)/log (n:ℝ)
  have l := hn.plus
  have tp := past.t_pos
  have xlo : 8/100 ≤ x := by
    apply (le_div_iff₀ l).mpr
    unfold Ready at ready
    linarith only [ready]
  have xhi : x ≤ 1 := (div_le_one l).mpr past.log_le
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) xlo
  have r0 : Diameter250.Fast.Ready n t := by
    unfold Diameter250.Fast.Ready
    unfold Ready at ready
    linarith only [ready, l]
  have many : (10:ℝ)^50 ≤ t := by
    linarith only [Diameter250.Fast.ample hn past r0, hn.long]
  let b := 4999998/10^14*x
  have bp : 0 < b := by unfold b; positivity
  have good : 0 < 1-b := by unfold b; linarith only [xhi]
  let v : ℕ := ⌈t/(1-b)⌉₊
  have vlo : (t:ℝ) ≤ (1-b)*v := (div_le_iff₀' good).mp (Nat.le_ceil _)
  have vp : 0 < (v:ℝ) := pos_of_mul_pos_right (tp.trans_le vlo) good.le
  have vhi : (v:ℝ) - t ≤ 4999998/10^14*x*v + 1 := by
    have c := Nat.ceil_lt_add_one (show 0 ≤ t/(1-b) by positivity)
    change (v:ℝ) < _ at c
    have d := mul_lt_mul_of_pos_right c good
    rw [add_mul,div_mul_cancel₀ _ good.ne'] at d
    change (v:ℝ)-t ≤ b*v+1
    linarith only [d,bp]
  have tv : t < v := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [vlo,mul_pos bp vp]
  let h : ℕ := ⌈((v:ℝ)+t/10^18)/10000000⌉₊
  have gap : (v:ℝ) + t/10^18 ≤ 10000000*h :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 10000000)).mp (Nat.le_ceil _)
  have hi : 10000000*(h:ℝ) ≤ (v:ℝ)+t/10^18+10000000 := by
    have c : (h:ℝ) < ((v:ℝ)+t/10^18)/10000000+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [c]
  have v2 : (v:ℝ) ≤ 10000000*h := by linarith only [gap,tp]
  have th : (t:ℝ) ≤ 10000000*h := (Nat.cast_le.mpr tv.le).trans v2
  have step : 10000000*(h:ℝ)-t ≤ 4999999/10^14 * x * (10000000*h) := by
    linarith only [hi,vhi,mul_le_mul_of_nonneg_left v2 xp.le,
      mul_le_mul_of_nonneg_right xlo (show (0:ℝ) ≤ 10000000*h by positivity), th, many]
  have size : 100000000*10000000*h ≤ 100000006*t := by
    have z := mul_le_mul_of_nonneg_right xhi (Nat.cast_nonneg (α:=ℝ) h)
    have u : 100000000*10000000*(h:ℝ) ≤ 100000006*t := by linarith only [z,step,Nat.cast_nonneg (α:=ℝ) h]
    exact_mod_cast u
  refine ⟨v,h,tv,gap,size,?_,?_⟩
  · have nat : t ≤ 10000000*h := by exact_mod_cast th
    rw [Nat.cast_sub nat,Nat.cast_mul,Nat.cast_ofNat]
    have e : x*log (n:ℝ) = log (t:ℝ) := div_mul_cancel₀ _ l.ne'
    have a := mul_le_mul_of_nonneg_right step l.le
    rw [← e]
    linarith only [a,mul_nonneg (mul_nonneg xp.le l.le) (Nat.cast_nonneg (α:=ℝ) h)]
  exact progress (by linarith only [hn.long]) (zero_lt_one.trans_le past.one_le_log_t)
    (Diameter250.Fast.log_step tp vp vlo)


end Diameter250.Faster.Independent.SharpClimb
