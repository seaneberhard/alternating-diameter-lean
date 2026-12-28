import Six.TrainingLayers
import Six.TrainingTelescope

/-! Absence of a training gain bounds the available volume. This gives
both the mask fee and the list bound at the radii of lines 1477–1498. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
open CostTrainRow (Row)
variable {n j t : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {q : State} {v : CostTrain.Column} {b : Row} {μ : Law (A n)}

theorem envelope {e x y : ℝ} {k : ℕ} (good : Good z ord q)
    (ng : ¬ Gain z ord q v)
    (gpos : 0 < (v.G:ℝ)/100) (hpos : 0 < (v.H:ℝ)/10)
    (lo : 3 ≤ x) (hi : x ≤ M₀) (he : 0 ≤ e) (ex : e ≤ x)
    (acc : Accurate z ord (e*q.r) k μ)
    (grow : q.k ≤ (k:ℝ)) (kn : k ≤ n) (yp : 0 < y) (yk : y*q.k ≤ (k:ℝ)) :
    E z ord (x*q.r) - q.U ≤
      ((x / y^((v.H:ℝ)/10))^(1/((v.G:ℝ)/100)) - 1)*q.U := by
  have hu := q.hU
  have hr := q.hr
  have hX : 1 ≤ x := by linarith
  have bigger := le_mul_of_one_le_left hr.le hX
  have hE := hu.trans_le (good.vol.le.trans (increasing hr.le bigger))
  have hk := q.hk.trans_le grow
  let s : State := ⟨x*q.r, E z ord (x*q.r), (k:ℝ), hr.trans_le bigger, hE, hk⟩
  have ratio : s.r/q.r = x := mul_div_cancel_right₀ _ hr.ne'
  have gs : Good z ord s := by
    obtain ⟨u,low,_,eq,_⟩ := good.law
    have inc := (Nat.cast_le (α:=ℝ)).mp (eq.symm.le.trans grow)
    exact ⟨good.size.trans bigger,rfl,k,low.trans inc,kn,rfl,μ,
      acc.enlarge (mul_nonneg he hr.le) (mul_le_mul_of_nonneg_right ex hr.le)⟩
  have small : (s.U/q.U)^((v.G:ℝ)/100) * (s.k/q.k)^((v.H:ℝ)/10) < x := by
    by_contra! f
    exact ng ⟨s,gs,lo.trans ratio.ge,ratio.le.trans hi,grow,ratio.le.trans f⟩
  have bound : s.U/q.U ≤ (x / y^((v.H:ℝ)/10))^(1/((v.G:ℝ)/100)) := by
    have sp := s.hU
    have xp := zero_lt_one.trans_le hX
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) gpos,
      le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow yp.le
      ((le_div_iff₀ q.hk).mpr yk) hpos.le) (by positivity)) small.le
  rw [sub_mul,one_mul]
  exact sub_le_sub ((div_le_iff₀ hu).mp bound) le_rfl

theorem rowEnvelope (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0158:ℝ)) (ku : q.k ≤ q.U)
    (ng : ¬ Gain z ord q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ μ)
    {x : ℝ} (low : 3 ≤ x) (high : x ≤ M₀) (le : (b.s:ℝ)/100 ≤ x) :
    E z ord (x*q.r) - q.U ≤
      ((x / ((b.b:ℝ)/1000-0.00001)^((v.H:ℝ)/10))^(1/((v.G:ℝ)/100)) - 1)*q.U := by
  refine envelope good ng paid.G_pos paid.H_pos low high paid.row.s_pos.le le mask ?_
    ?_ paid.row.B_pos ?_
  · rw [ht]
    exact Nat.cast_le.mpr (Nat.le_floor (le_mul_of_one_le_left (by positivity)
      (by linarith only [paid.row.two_p_le,paid.row.p_low])))
  · have hpow := hn.power (x := 0.0158) (y := 1) (by norm_num)
    rw [rpow_one] at hpow
    have lim : (b.b:ℝ)/1000 ≤ log (n:ℝ)^10 :=
      le_trans (by linarith only [hn.long,paid.row.b_le_c,paid.row.c_sub_p,paid.row.two_p_le])
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    have kt : (t:ℝ) ≤ (n:ℝ)^(0.0158:ℝ) := ht ▸ ku.trans small.le
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (by positivity)).trans
      ((mul_le_mul lim kt (by positivity) (by positivity)).trans hpow)
  · rw [ht]
    have big : 100000 ≤ (t:ℝ) := by
      apply le_trans _ (Nat.cast_le.mpr lo)
      apply le_trans _ (start_sq n)
      exact le_trans (by linarith only [hn.long])
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    linarith only [big, Nat.lt_floor_add_one ((b.b:ℝ)/1000*t)]

theorem listEnvelope (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0158:ℝ)) (ku : q.k ≤ q.U)
    (ng : ¬ Gain z ord q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ μ)
    (i : ℕ) (low : b.N ≤ i) (high : i ≤ b.N+205) :
    E z ord ((4.86*1.434^i-2.445)*q.r) - q.U ≤
      CostTrainPower.term 4.86 i ((b.b:ℝ)/1000-0.00001) (v.H/10) (v.G/100)*q.U := by
  have bound : 3 ≤ 4.86*(1.434:ℝ)^i :=
    by linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1.434) (n := i)]
  have lim : 4.86*(1.434:ℝ)^i ≤ M₀ := by
    have sub := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.434) high
    unfold M₀
    linarith only [paid.row.list_upper,sub,bound]
  have ok : (b.s:ℝ)/100 ≤ 4.86*(1.434:ℝ)^i := by
    linarith only [paid.row.list_lower,pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.434) low]
  have hp : 0 ≤ 4.86*(1.434:ℝ)^i-2.445 := by linarith only [bound]
  apply le_trans _ (rowEnvelope hn good small ku ng paid ht lo mask bound lim ok)
  exact sub_le_sub (increasing (mul_nonneg hp q.hr.le)
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) q.hr.le)) le_rfl

theorem maskEnvelope (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0158:ℝ)) (ku : q.k ≤ q.U)
    (ng : ¬ Gain z ord q v) (paid : CostTrain.Valid v b)
    (ht : q.k = (t:ℝ)) (lo : start n ≤ t)
    (mask : Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ μ)
    (old : Law (A n)) (acc : Accurate z ord q.r t old) :
    E z ord (((if (b.p:ℝ)/10000 = 0.5 then 1 else (b.s:ℝ)/100) + 3.01)*q.r) - q.U ≤
      CostTrain.theta v b * q.U := by
  have up : (b.s:ℝ)/100 + 3.01 ≤ M₀ := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.434)
      (Nat.le_add_right b.N 205)
    unfold M₀
    linarith only [paid.row.list_upper,paid.row.list_lower,h,paid.row.s_pos]
  unfold CostTrain.theta CostTrainPrice.theta
  split
  · have tn : t ≤ n := by
      obtain ⟨k,_,le,eq,_⟩ := good.law
      rwa [← Nat.cast_injective (R := ℝ) (eq.symm.trans ht)]
    have h := envelope (x:=4.01) (e:=1) (y:=1) good ng paid.G_pos paid.H_pos
      (by norm_num) (by norm_num [M₀]) (by norm_num) (by norm_num) (μ:=old) (k:=t)
      (by rwa [one_mul]) ht.le tn (by norm_num) (by rw [one_mul,ht])
    rw [Real.one_rpow,div_one] at h
    rw [show (1:ℝ) + 3.01 = 4.01 by norm_num]
    exact h
  · exact rowEnvelope hn good small ku ng paid ht lo mask
      (by linarith only [paid.row.s_pos]) up (by linarith)

end Six.Training
#print axioms Six.Training.maskEnvelope
