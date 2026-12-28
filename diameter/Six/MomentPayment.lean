import Six.MomentTraining

/-!
# Pricing the training batch

Paper lines 783–795, 1584–1592, 3030–3040 and 3148–3151. The unused
0.00002 in the identity pays for the loss in the probability of a
certified input. The dummy record uses the volume of the original ball.
-/

noncomputable section
open Finset Real Babai Babai.Alt Diameter250 Vtlean.NonVN
open Six.MomentTraining Six.CostTrainRow
open scoped Classical
namespace Six.MomentPayment

variable {n k i j q f m' N : ℕ} {b c s p out : ℝ}
  {W B C E : Finset (A n)}

theorem big (hn : Room n) (hk : start n ≤ k) : 200000 ≤ k := by
  have lg : 200000 ≤ log (n:ℝ) := by linarith only [hn.long]
  have h : 200000 ≤ (k:ℝ) :=
    lg.trans ((le_self_pow₀ (by linarith only [lg]) (by decide : (2:ℕ) ≠ 0)).trans
      ((start_sq n).trans (Nat.cast_le.mpr hk)))
  exact_mod_cast h

theorem log_big (hn : Room n) : C₁ ≤ log (n:ℝ)^10 :=
  (by norm_num [C₁] : C₁ ≤ ((10:ℝ)^60)^10).trans
    (pow_le_pow_left₀ (by norm_num) hn.long 10)

theorem room (hn : Room n) (hk : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ)) :
    4*k ≤ n ∧ 2*(k:ℝ) ≤ (n:ℝ)^(162/10000:ℝ) ∧ 10 ≤ (n:ℝ)^(1/100000:ℝ) := by
  have hl : 10 ≤ log (n:ℝ)^10 :=
    (by norm_num [C₁] : 10 ≤ C₁).trans (log_big hn)
  have a : 10*(k:ℝ) ≤ (n:ℝ)^(162/10000:ℝ) :=
    (mul_le_mul hl hk (by positivity) (by positivity)).trans (hn.power (by norm_num))
  refine ⟨?_,by linarith only [a,Nat.cast_nonneg (α:=ℝ) k],?_⟩
  · have e := a.trans (rpow_le_self_of_one_le hn.one.le (by norm_num))
    exact_mod_cast (show 4*(k:ℝ) ≤ n by linarith only [e,Nat.cast_nonneg (α:=ℝ) k])
  exact (hl.trans hn.spare).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

theorem identity (row : Valid b c s p out N) :
    (2*alpha c p out + 0.000005)*p =
      0.4754*z c p - 2*gamma c out - 0.00002 := by
  have pp : 0 < p := by linarith only [row.p_low]
  unfold alpha
  field_simp
  ring

private theorem constant (hn : Room n) (hk : 1 ≤ k) (hi : i ≤ k) :
    2 * (2 * C₁ * C₁^i)^2 ≤ (n:ℝ)^(0.00002*(k:ℝ)) := by
  let x := (n:ℝ)^(1/10^12:ℝ)
  have hc : C₁ ≤ x := (log_big hn).trans hn.spare
  have ha : 2 ≤ x := (by norm_num [C₁] : 2 ≤ C₁).trans hc
  have hp : 0 ≤ C₁ := by norm_num [C₁]
  have hx : 0 ≤ x := hp.trans hc
  refine (mul_le_mul ha (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (mul_le_mul ha hc hp hx) (pow_le_pow_left₀ hp hc i)
      (by positivity) (by positivity)) 2) (sq_nonneg _) hx).trans ?_
  rw [← sq,← pow_add,← pow_mul,← pow_succ']
  unfold x
  rw [← rpow_mul_natCast hn.pos.le]
  apply rpow_le_rpow_of_exponent_le hn.one.le
  push_cast
  linarith only [Nat.one_le_cast (α:=ℝ) |>.mpr hk,Nat.cast_le (α:=ℝ) |>.mpr hi]

theorem price (hn : Room n) (hk : 1 ≤ k) (row : Valid b c s p out N)
    (ip : i = ⌊p*k⌋₊) (qz : q = ⌈z c p*k⌉₊) (j f : ℕ) :
    width n c p out ^ i * (upper n f i j *
        (MomentTrace.base n f i j * (n:ℝ)^(-0.4754*(q:ℝ)))) ≤
      (lower n f i j * (n:ℝ)^(-gamma c out*(k:ℝ)))^2 := by
  have pp : 0 < p := by linarith only [row.p_low]
  have ii : (i:ℝ) ≤ p*k := by rw [ip]; exact Nat.floor_le (by positivity)
  have ik : i ≤ k := Nat.cast_le (α:=ℝ) |>.mp (ii.trans
    (mul_le_of_le_one_left (by positivity)
      (by linarith only [row.two_p_le,row.b_le_c,row.c_sub_p])))
  have qq : z c p * k ≤ q := by rw [qz]; exact Nat.le_ceil _
  have h : 2 * (2 * C₁ * C₁^i)^2 *
      (width n c p out ^ i * (n:ℝ)^(-0.4754*(q:ℝ))) ≤
      ((n:ℝ)^(-gamma c out*(k:ℝ)))^2 := by
    rw [width_pow]
    refine (mul_le_mul_of_nonneg_right (constant hn hk ik) (by positivity)).trans ?_
    rw [← rpow_add hn.pos, ← rpow_add hn.pos,← rpow_mul_natCast hn.pos.le,Nat.cast_ofNat]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    have h := mul_le_mul_of_nonneg_left ii
      (by linarith only [row.alpha_low] : 0 ≤ 2*alpha c p out + 0.000005)
    rw [← mul_assoc,identity row] at h
    linarith only [h,qq]
  have hp : 0 < C₁ := by norm_num [C₁]
  unfold upper lower
  rw [div_mul_eq_mul_div,div_pow,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (MomentTrace.base n f i j))]


theorem cost_bound (hn : Room n)
    (card : (n:ℝ)^((k:ℝ)/2) ≤ (m':ℝ)) (ip : i = ⌊p*k⌋₊)
    (len : (i:ℝ)+j+q ≤ c*k) (ql : 10000 ≤ (q:ℝ)) (qh : (q:ℝ) ≤ 0.0975*k) :
    cost n k j m' c p / (m':ℝ) ≤ (n:ℝ)^(-0.99*(q:ℝ)) := by
  have nn := hn.pos
  have mp : 0 < (m':ℝ) := (rpow_pos_of_pos nn _).trans_le card
  have hl : 2 ≤ log (n:ℝ)^10 := (by norm_num [C₁] : 2 ≤ C₁).trans (log_big hn)
  have halves (x : ℝ) (h : x+1/10^12 ≤ -0.99*(q:ℝ)) :
      (n:ℝ)^x ≤ (n:ℝ)^(-0.99*(q:ℝ)) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans (hn.power h)
  have f : p*k < (i:ℝ)+1 := by rw [ip]; exact Nat.lt_floor_add_one _
  have a : (n:ℝ)^(-(c-p)*(k:ℝ)) * (n.descFactorial j:ℝ) ≤
      (n:ℝ)^(-0.99*(q:ℝ)) / 2 := by
    refine (mul_le_mul_of_nonneg_left (slots_le n j) (by positivity)).trans ?_
    rw [← Real.rpow_natCast (n:ℝ) j,← rpow_add nn]
    exact halves _ (by linarith only [f,len,ql])
  have b : 1 / (m':ℝ) ≤ (n:ℝ)^(-0.99*(q:ℝ)) / 2 := by
    refine (one_div_le_one_div_of_le (by positivity) card).trans ?_
    rw [one_div,← rpow_neg nn.le]
    exact halves _ (by linarith only [qh,ql])
  rw [cost,add_div,mul_assoc,mul_div_cancel_left₀ _ mp.ne']
  linarith only [a,b]

theorem split (hn : Room n) (hk : start n ≤ k) (row : Valid b c s p out N)
    {l : ℕ} (lo : k < l) (up : l ≤ ⌊c*k⌋₊) (ip : i = ⌊p*k⌋₊)
    (qz : q = ⌈z c p*k⌉₊) (jp : j = l-i-q) :
    i+j+q=l ∧ 0 < j ∧ j ≤ k ∧ (i:ℝ)+j+q ≤ c*k := by
  have kp : 200000 ≤ (k:ℝ) := by exact_mod_cast big hn hk
  have pp : 0 < p := by linarith only [row.p_low]
  have cp : 0 < c := by linarith only [pp,row.two_p_le,row.b_le_c]
  have pmax : p < 0.69 := by linarith only [row.two_p_le,row.b_le_c,row.c_sub_p]
  have p1 : (i:ℝ) ≤ p*k := by rw [ip]; exact Nat.floor_le (by positivity)
  have p2 : p*k < (i:ℝ)+1 := by rw [ip]; exact Nat.lt_floor_add_one _
  have sp : 0 < z c p := by linarith only [row.z_low]
  have q2 : (q:ℝ) < z c p*k + 1 := by rw [qz]; exact Nat.ceil_lt_add_one (by positivity)
  have low : (i:ℝ)+q < k := by
    linarith only [kp,p1,q2,mul_le_mul_of_nonneg_right pmax.le (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_right row.z_high.le (Nat.cast_nonneg (α:=ℝ) k)]
  have a : i+q < k := by exact_mod_cast low
  have eq : i+j+q=l := by omega
  have len : (i:ℝ)+j+q ≤ c*k := by
    rw [← Nat.cast_add,← Nat.cast_add,eq]
    exact (Nat.cast_le.mpr up).trans (Nat.floor_le (by positivity))
  have t : (j:ℝ) ≤ k := by
    linarith only [kp,p2,len,Nat.cast_nonneg (α:=ℝ) q,
      mul_le_mul_of_nonneg_right row.c_sub_p.le (Nat.cast_nonneg (α:=ℝ) k)]
  exact ⟨eq,by omega,Nat.cast_le.mp t,len⟩



/-- Only the actual masked reports for these lengths. -/
def tests (W : Finset (A n)) (F : Finset (Fin n)) (mask : Babai.Law E)
    (i j k : ℕ) (c p out : ℝ) : Prop :=
  ∀ P : Tuples n (i+j), Nonempty (MomentLayer.Data W P F mask
    (lower n F.card i j) (upper n F.card i j) 1 (cost n k j W.card c p)
    (width n c p out ^ i))

theorem layer (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (row : Valid b c s p out N) (F : Finset (Fin n))
    (many : (n:ℝ)^(499999/1000000:ℝ) ≤ F.card)
    (μ : Babai.Law B) (mask : Babai.Law E)
    (mix : μ.Mixes (Tuples n k) (MomentCheapRow.eps n k))
    (hm : mask.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n k))
    (hw : W.Nonempty) (len : ∀ v ∈ B, ∀ x ∈ W, v*x ∈ C)
    (sep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val):ℝ) ≤ (n:ℝ)^(0.524:ℝ))
    (card : (n:ℝ)^((k:ℝ)/2) ≤ (W.card:ℝ))
    {l : ℕ} (lo : k < l) (up : l ≤ ⌊c*k⌋₊)
    (ip : i = ⌊p*k⌋₊) (qz : q = ⌈z c p*k⌉₊) (jp : j = l-i-q)
    (data : tests W F mask i j k c p out) :
    OnLayer (μ.product (Babai.Law.uniform hw) len) l ((n:ℝ)^(-gamma c out*(k:ℝ))) := by
  obtain ⟨eq,_,jk,test⟩ := split hn hk row lo up ip qz jp
  obtain ⟨space,cap,large⟩ := room hn small
  have bk := big hn hk
  have kp : 1 ≤ k := by omega
  have fit : F.card ≤ n := by simpa using F.card_le_univ
  have short : (k:ℝ) ≤ (n:ℝ)^(162/10000:ℝ) :=
    small.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have hj := Nat.sub_add_cancel jk
  have sc := MomentRates.of_row row bk space short large fit many ip qz test hj
  have pref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(162/10000:ℝ) := by
    refine le_trans ?_ cap
    rw [Nat.cast_add]
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr sc.i_le,Nat.cast_le (α:=ℝ) |>.mpr jk]
  have low : 0 < lower n F.card i j := by
    have fp := sc.fpos
    have np := hn.pos
    have jp := slots_pos (show j ≤ n by omega)
    unfold slots at jp
    unfold lower C₁ MomentTrace.base
    positivity
  rw [← eq]
  exact MomentCheap.random_layer F sc hj pref μ mask mix hm hw len sep data
    (cost_bound hn card ip test sc.q_bounds.1 sc.q_bounds.2)
    low (by unfold width; positivity) (by positivity) (price hn kp row ip qz j F.card)

#print axioms layer
end Six.MomentPayment
end
