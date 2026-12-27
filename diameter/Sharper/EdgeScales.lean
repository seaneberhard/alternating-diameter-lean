import EdgeSetup
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.EdgeScales
open Diameter250.Code EdgeSetup
variable {n m : ℕ}

theorem avg (h : Data n m) :
    3155/10000*log (n:ℝ) ≤ (lengthT n m:ℝ)*m/n ∧
    (lengthT n m:ℝ)*m/n ≤ 3156/10000*log (n:ℝ) := by
  have np := h.room.pos
  have lp := h.room.plus
  have mp := h.mp
  have mn : (m:ℝ) ≤ n := Nat.cast_le.mpr h.long.mn
  constructor
  · exact (le_div_iff₀ np).mpr ((div_le_iff₀ mp).mp (Nat.le_ceil _))
  apply (div_le_iff₀ np).mpr
  have up : (lengthT n m:ℝ) < 3155/10000*log (n:ℝ)*n/m+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have e := (lt_div_iff₀ mp).mp (show (lengthT n m:ℝ)-1 < 3155/10000*log (n:ℝ)*n/m by
    linarith only [up])
  linarith only [e,mn,mul_le_mul_of_nonneg_right h.room.long np.le]

theorem under (h : Data n m) : lengthT n m ≤ span n m true := by
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ h.mp.le
  apply mul_le_mul_of_nonneg_right _ h.room.pos.le
  norm_num [signalSize]
  linarith only [h.long.lower,h.room.plus]

theorem length (h : Data n m) : Cover.Range n (lengthT n m) := by
  have np := h.room.pos
  have mp := h.mp
  have lp := h.room.plus
  have tp : 0 < lengthT n m := Nat.ceil_pos.mpr (by positivity)
  have tl := under h
  refine ⟨?_,(log_le_log (Nat.cast_pos.mpr tp) (Nat.cast_le.mpr tl)).trans h.long.range.small,
    tl.trans h.long.range.le,tp⟩
  apply le_of_mul_le_mul_right _ mp
  have v := h.room.power (x:=804/1000) (y:=1) (by norm_num)
  rw [rpow_one] at v
  apply le_trans (mul_le_mul
    (pow_le_pow_right₀ (by linarith only [h.room.L]) (by decide : (2:ℕ) ≤ 10)) h.high
    mp.le (by positivity))
  exact v.trans ((le_mul_of_one_le_left np.le
    (by linarith only [h.room.long])).trans ((le_div_iff₀ np).mp (avg h).1))

theorem pool (_h : Data n m) (w : A n) :
    (quotaH n m:ℝ)*((light w (width n m)).card:ℝ) ≤ (n:ℝ)*m := by
  let H := quotaH n m
  have v := light_le w (TrimRate.cap m H)
  have z := Nat.mul_le_mul_left n (Nat.div_mul_le_self (1000000*m) H)
  change n * (TrimRate.cap m H * H) ≤ n*(1000000*m) at z
  unfold width
  exact_mod_cast (show H*(light w (TrimRate.cap m H)).card ≤ n*m by
    nlinarith only [Nat.mul_le_mul_right H v,z])

theorem weighted (h : Data n m) (w : A n) :
    (quotaH n m:ℝ)*massL w m ≤ 3156/10000*log (n:ℝ) := by
  have np := h.room.pos
  unfold massL
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  linarith only [mul_le_mul_of_nonneg_left (pool h w) (Nat.cast_nonneg (α:=ℝ) (lengthT n m)),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ np).mp (avg h).2) np.le]

theorem top (h : Data n m) (w : A n) : massL w m ≤ 11/100*log (n:ℝ) := by
  have q : (3:ℝ) ≤ quotaH n m := by exact_mod_cast quota_lo n m
  have z : 0 ≤ massL w m := by unfold massL; positivity
  linarith only [weighted h w,mul_le_mul_of_nonneg_right q z,h.room.plus]

end Diameter250.Faster.Independent.EdgeScales
end
