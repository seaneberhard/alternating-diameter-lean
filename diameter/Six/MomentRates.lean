import Six.MomentCheapRow
import Six.CostTrainRow

/-!
# Rounded exponents for the weaker mask estimate

The inequalities of paper lines 1559–1565 and 3102–3151 are proved here
from the checked training rows. We allow two units of rounding on h.
-/
noncomputable section
open Finset Real Babai Babai.Alt Six.MomentCheapRow
open scoped Classical
namespace Six.MomentRates

def price (n k q : ℕ) := (n:ℝ)^(-2*(q:ℝ)-0.0004*(k:ℝ))

structure Scale (n f i k h q : ℕ) : Prop where
  big : 200000 ≤ k
  room : 4*k ≤ n
  small : (k:ℝ) ≤ (n:ℝ)^(162/10000:ℝ)
  huge : 10 ≤ (n:ℝ)^(1/100000:ℝ)
  fit : f ≤ n
  many : (n:ℝ)^(499999/1000000:ℝ) ≤ f
  i_le : i ≤ k
  q_bounds : 10000 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 0.0975*k
  savings :
    2*(q:ℝ)+0.0004*k ≤ 0.4837*((h:ℝ)-4*q) + 0.9837*q ∧
    2*(q:ℝ)+0.0004*k ≤ 0.4837*((h:ℝ)-2*q) ∧
    2*(q:ℝ)+0.0004*k ≤ 0.9837*(h:ℝ) - 0.500001*i

variable {n f i k h q j b : ℕ}

open CostTrainRow in
theorem of_row {b c s p out : ℝ} {N : ℕ} (row : Valid b c s p out N)
    (big : 200000 ≤ k) (room : 4*k ≤ n)
    (small : (k:ℝ) ≤ (n:ℝ)^(162/10000:ℝ))
    (huge : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (fit : f ≤ n) (many : (n:ℝ)^(499999/1000000:ℝ) ≤ f)
    (ip : i = ⌊p * k⌋₊) (qz : q = ⌈z c p * k⌉₊)
    (len : (i:ℝ) + j + q ≤ c*k) (hj : h+j=k) :
    Scale n f i k h q := by
  have bk : 200000 ≤ (k:ℝ) := by exact_mod_cast big
  have kp : 0 < (k:ℝ) := by linarith only [bk]
  have pp : 0 ≤ p := by linarith only [row.p_low]
  have i1 : (i:ℝ) ≤ p*k := by rw [ip]; exact Nat.floor_le (by positivity)
  have i2 : p*k < (i:ℝ)+1 := by rw [ip]; exact Nat.lt_floor_add_one _
  have q1 : z c p * k ≤ q := by rw [qz]; exact Nat.le_ceil _
  have q2 : (q:ℝ) < z c p * k + 1 := by
    rw [qz]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith only [row.z_low]) kp.le)
  have y1 : y c p * k ≤ (h:ℝ) + 1 := by
    have he : (h:ℝ) + j = k := by exact_mod_cast hj
    unfold y
    linarith only [i2,q1,len,he]
  have il : i ≤ k := Nat.cast_le (α:=ℝ) |>.mp (i1.trans
    (mul_le_of_le_one_left kp.le (by linarith only [row.two_p_le,row.b_le_c,row.c_sub_p])))
  have zmax : z c p ≤ 0.09675 := by
    unfold z
    linarith only [row.p_low,row.two_p_le,row.b_le_c]
  refine ⟨big,room,small,huge,fit,many,il,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · linarith only [bk,q1,mul_lt_mul_of_pos_right row.z_low kp]
  · linarith only [bk,q2,mul_le_mul_of_nonneg_right zmax kp.le]
  · linarith only [bk,q2,y1,mul_lt_mul_of_pos_right row.first_margin kp]
  · linarith only [bk,q2,y1,mul_lt_mul_of_pos_right row.second_margin kp]
  · linarith only [bk,i1,q2,y1,mul_lt_mul_of_pos_right row.third_margin kp]

namespace Scale
variable (s : Scale n f i k h q)
include s

theorem one : 1 ≤ (n:ℝ) := by
  have := s.big
  have := s.room
  exact_mod_cast (show 1 ≤ n by omega)

theorem pos : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one s.one

theorem fpos : 0 < f :=
  Nat.cast_pos.mp ((rpow_pos_of_pos s.pos _).trans_le s.many)

theorem squareScale : MomentWideArrow.Scale n k q := by
  have x : 0 ≤ (n:ℝ)^(162/10000:ℝ) := by positivity
  exact ⟨Nat.one_le_cast.mp s.one,s.huge,by linarith only [s.small,x],
    by linarith only [s.small,s.q_bounds.2,x]⟩

private theorem width : 8*(k:ℝ) ≤ (n:ℝ)^(1621/100000:ℝ) := by
  refine (mul_le_mul ((by norm_num : (8:ℝ) ≤ 10).trans s.huge) s.small
    (by positivity) (by positivity)).trans ?_
  rw [← rpow_add s.pos]
  exact rpow_le_rpow_of_exponent_le s.one (by norm_num)

theorem ratios :
    2*(i:ℝ)/f ≤ (n:ℝ)^(-(4837/10000:ℝ)) ∧
    2*(i:ℝ)/n ≤ (n:ℝ)^(-(9837/10000:ℝ)) ∧
    (n:ℝ)/f ≤ (n:ℝ)^(500001/1000000:ℝ) := by
  have hi : 2*(i:ℝ) ≤ (n:ℝ)^(1621/100000:ℝ) := by
    refine le_trans ?_ s.width
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr s.i_le, Nat.cast_nonneg (α:=ℝ) k]
  have hf := rpow_pos_of_pos s.pos (499999/1000000)
  refine ⟨?_,?_,?_⟩
  · refine (div_le_div₀ (by positivity) hi hf s.many).trans ?_
    rw [← rpow_sub s.pos]
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)
  · refine (div_le_div_of_nonneg_right hi s.pos.le).trans ?_
    rw [← Real.rpow_sub_one s.pos.ne']
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)
  · refine (div_le_div_of_nonneg_left s.pos.le hf s.many).trans ?_
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← rpow_sub s.pos]
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)

theorem probability_price {b : ℕ} (hb : b ≤ i) (high : h < b+2*q) :
    ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^(min h b) ≤ price n k q := by
  have np := s.pos
  unfold price
  rcases le_or_gt b h with small | large
  · rw [min_eq_right small, ← mul_pow, mul_comm ((n:ℝ)/f), div_mul_div_cancel₀ np.ne']
    refine (pow_le_pow_left₀ (by positivity) s.ratios.1 b).trans ?_
    rw [← rpow_mul_natCast np.le]
    have x : (h:ℝ) ≤ b+2*q := by exact_mod_cast high.le
    exact rpow_le_rpow_of_exponent_le s.one (by linarith only [x,s.savings.2.1])
  · rw [min_eq_left large.le]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) s.ratios.2.2 b)
      (pow_le_pow_left₀ (by positivity) s.ratios.2.1 h) (by positivity) (by positivity)).trans ?_
    rw [← rpow_mul_natCast np.le, ← rpow_mul_natCast np.le, ← rpow_add np]
    exact rpow_le_rpow_of_exponent_le s.one
      (by linarith only [Nat.cast_le (α:=ℝ) |>.mpr hb, s.savings.2.2])


theorem absorb :
    30*(2:ℝ)^i * price n k q ≤ (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
  have two : 2 ≤ (n:ℝ)^(1/100000:ℝ) := (by norm_num : (2:ℝ) ≤ 10).trans s.huge
  have thirty : 30 ≤ ((n:ℝ)^(1/100000:ℝ))^2 :=
    (by norm_num : (30:ℝ) ≤ 10^2).trans (pow_le_pow_left₀ (by norm_num) s.huge _)
  unfold price
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul thirty (pow_le_pow_left₀ (by norm_num) two i)
      (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [← pow_add, ← rpow_mul_natCast s.pos.le, ← rpow_add s.pos]
  have hk : 200000 ≤ (k:ℝ) := by exact_mod_cast s.big
  apply rpow_le_rpow_of_exponent_le s.one
  push_cast
  linarith only [hk, Nat.cast_le (α:=ℝ) |>.mpr s.i_le]



theorem eps_le : eps n k ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos s.one
  (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

theorem ratio (b : ℕ) : ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^b ≤ 1 := by
  rw [← mul_pow,mul_comm ((n:ℝ)/f),div_mul_div_cancel₀ s.pos.ne']
  exact pow_le_one₀ (by positivity) (s.ratios.1.trans
    (Real.rpow_le_one_of_one_le_of_nonpos s.one (by norm_num)))

theorem eps_sq : eps n k ^ 2 ≤ price n k q := by
  unfold eps price
  rw [← rpow_mul_natCast s.pos.le,Nat.cast_ofNat]
  exact rpow_le_rpow_of_exponent_le s.one
    (by linarith only [s.q_bounds.2,Nat.cast_nonneg (α:=ℝ) k])

theorem eps_saving : eps n k * saving n q ≤ price n k q := by
  unfold eps saving price
  rw [← rpow_add s.pos]
  exact rpow_le_rpow_of_exponent_le s.one
    (by linarith only [s.q_bounds.2,Nat.cast_nonneg (α:=ℝ) k])

theorem square_price {t : ℝ} (cond : t = eps n k ∨ (t = 1 ∧ h < b+4*q)) :
    ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^b * (t * saving n q) ≤ price n k q := by
  rcases cond with rfl|⟨rfl,high⟩
  · exact (mul_le_of_le_one_left (by unfold eps saving; positivity) (s.ratio b)).trans s.eps_saving
  rw [one_mul,← mul_pow,mul_comm ((n:ℝ)/f),div_mul_div_cancel₀ s.pos.ne']
  unfold saving price
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s.ratios.1 b)
    (by positivity)).trans ?_
  rw [← rpow_mul_natCast s.pos.le,← rpow_add s.pos]
  have x : (h:ℝ) ≤ b+4*q := by exact_mod_cast high.le
  exact rpow_le_rpow_of_exponent_le s.one (by linarith only [x,s.savings.1])

variable {Ω : Type} [Fintype Ω] {S : Ω → Finset (Fin i)} {a : Ω → ℝ}

theorem absolute_price (r : Absolute n h q S a)
    (M : Finset (Fin i)) {t : ℝ}
    (cond : t = eps n k ∨ (t = 1 ∧ h < M.card+4*q)) :
    ((n:ℝ)/f)^M.card * (t * (∑ v with M ⊆ S v, |a v|)) ≤ 3 * price n k q := by
  have tn : 0 ≤ t := by
    rcases cond with rfl|⟨rfl,_⟩
    · unfold eps; positivity
    exact zero_le_one
  rcases le_or_gt (M.card+2*q) h with mid|last
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (r.square M mid) tn)
      (by positivity : 0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (s.square_price cond) (by norm_num : (0:ℝ) ≤ 3))
  have hm : M.card ≤ i := by simpa using M.card_le_univ
  obtain ⟨T,hT,card⟩ := exists_subset_card_eq (min_le_right h M.card)
  have prob : (∑ v with M ⊆ S v, |a v|) ≤ (2*(i:ℝ)/n)^(min h M.card) * 3 := by
    rw [← card]
    refine le_trans ?_ (r.pins T (by omega))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, hT.trans (mem_filter.mp hv).2⟩
  have t1 : t ≤ 1 := cond.elim (fun he => he.trans_le s.eps_le) (fun he => he.1.le)
  have est := (mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _) t1).trans prob
  refine (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
  rw [← mul_assoc,mul_comm _ (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (s.probability_price hm last) (by norm_num)

#print axioms absolute_price
#print axioms of_row
end Scale
end Six.MomentRates
end
