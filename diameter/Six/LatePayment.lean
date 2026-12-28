import Six.RouteDirty
import Six.NestExact

/-! Uniform numerical estimates for signed walks at every routing level,
at the longer signed walk lengths in lines 2663–2673. -/

noncomputable section
open Real Diameter250
namespace Six.LatePayment
open NestSigned NestExact

variable {n e : ℕ}

private lemma sign_count (hn : Room n) (m : ℕ) (low : 20 * log n ≤ (m:ℝ) + 1) :
    (n:ℝ)^3 ≤ (2:ℝ)^m := by
  have hp := hn.pos
  have h2 : 1/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
  norm_num
  linarith only [low, hn.L, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)]

private lemma length_bound (hn : Room n) (he : (2:ℝ)^e ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (m Q : ℕ) (high : (m:ℝ)+1 ≤ 20 * log n + 2) (hQ : Q = 2*(m+1)*2^e) :
    2*Q ≤ RouteDirty.size n e ∧ (8:ℝ)*Q ≤ (n:ℝ)^(0.075:ℝ) := by
  have hp := hn.pos
  have hq : (Q:ℝ) = 2*((m:ℝ)+1)*2^e := by exact_mod_cast hQ
  have room := NestWords.room hn.toLarge (δ:=0.0002) (by norm_num)
  constructor
  · apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    push_cast
    rw [hq]
    have hL : 4*((m:ℝ)+1) ≤ 100000 * log n := by linarith only [high, hn.L]
    linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (2:ℝ)^e)]
  · have hL : 16 * ((m:ℝ)+1) * 2 ≤ (n:ℝ)^(0.0002:ℝ) := by
      nlinarith only [room.absorb, high, hn.plus, sq_nonneg (log (n:ℝ))]
    rw [hq]
    calc
      _ = 16 * ((m:ℝ)+1) * 2^e := by ring
      _ ≤ 16 * ((m:ℝ)+1) * (2 * (n:ℝ)^(0.0748:ℝ)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ _ := by
        rw [←mul_assoc]
        apply (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (n:ℝ)^(0.0748:ℝ))).trans
        rw [← rpow_add hp]; norm_num

private lemma spare (hn : Room n) :
    (n:ℝ)^(-0.10:ℝ) ≤ (n:ℝ)^(-0.03:ℝ) / 48 := by
  have hp := hn.pos
  have hr := NestWords.room hn.toLarge (δ:=0.07) (by norm_num)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 48)]
  calc
    _ ≤ (n:ℝ)^(-0.10:ℝ) * (n:ℝ)^(0.07:ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hr.huge]) (by positivity)
    _ = _ := by rw [← rpow_add hp]; norm_num

/-- Both the sum over positive excess and the exceptional cycle diagrams
fit in half of the slack in NestCodes.Count. -/
theorem pay (hn : Room n) (he : (2:ℝ)^e ≤ 2*(n:ℝ)^(0.0748:ℝ))
    (m Q : ℕ) (hm : m = RoutePrices.blocks n) (hQ : Q = 2*(m+1)*2^e) :
    2*Q ≤ RouteDirty.size n e ∧ ((2*Q:ℕ):ℝ)^2 ≤ (n:ℝ)^(-0.5:ℝ)*n ∧
    ((8*Q:ℝ)^12 / n) ≤ 1/2 ∧
    2*((8*Q:ℝ)^12 / n) + (64*(m+1:ℝ)^2 * Q^3 / (2:ℝ)^m) ≤ (n:ℝ)^(-0.03:ℝ)/16 := by
  have hp := hn.pos
  have hl := hn.plus
  have eq : (m:ℝ)+1 = 2 * (⌈10*log (n:ℝ)⌉₊:ℝ) := by
    rw [← Nat.cast_add_one, hm, RoutePrices.count hn]
    push_cast
    rfl
  have low : 20 * log n ≤ (m:ℝ)+1 := by linarith only [eq,Nat.le_ceil (10*log (n:ℝ))]
  have high : (m:ℝ)+1 ≤ 20 * log n + 2 := by
    linarith only [eq,Nat.ceil_lt_add_one (show 0 ≤ 10*log (n:ℝ) by positivity)]
  obtain ⟨cost, length⟩ := length_bound hn he m Q high hQ
  have sq : ((2*Q:ℕ):ℝ)^2 ≤ (n:ℝ)^(-0.5:ℝ)*n := by
    calc
      _ ≤ ((n:ℝ)^(0.075:ℝ))^2 := by
        apply pow_le_pow_left₀ (by positivity) _ 2
        exact le_trans (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) Q]) length
      _ ≤ _ := by
        rw [← rpow_mul_natCast hp.le, ← rpow_add_one hp.ne']
        exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have branch : (8*Q:ℝ)^12 / n ≤ (n:ℝ)^(-0.10:ℝ) := by
    rw [div_le_iff₀ hp, ← rpow_add_one hp.ne']
    refine (pow_le_pow_left₀ (by positivity) length 12).trans ?_
    rw [← rpow_mul_natCast hp.le]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have small : (n:ℝ)^(-0.03:ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn.one.le (by norm_num)
  have mq : (m:ℝ) + 1 ≤ Q := by
    have pq := Nat.one_le_pow e 2 (by norm_num)
    have := Nat.mul_le_mul_left (2*(m+1)) pq
    exact_mod_cast (by omega : m+1 ≤ Q)
  have cy : 64*(m+1:ℝ)^2 * Q^3 / (2:ℝ)^m ≤ (n:ℝ)^(-0.10:ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^m)]
    calc
      _ ≤ 64*(Q:ℝ)^2 * Q^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) mq _) (by norm_num)) (by positivity)
      _ ≤ (8*Q:ℝ)^5 := by linarith only [show (0:ℝ) ≤ (Q:ℝ)^5 by positivity]
      _ ≤ ((n:ℝ)^(0.075:ℝ))^5 := pow_le_pow_left₀ (by positivity) length _
      _ ≤ (n:ℝ)^(-0.10:ℝ) * (n:ℝ)^3 := by
        rw [← rpow_mul_natCast hp.le, ← rpow_natCast (n:ℝ) 3, ← rpow_add hp]
        exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (sign_count hn m low) (by positivity)
  exact ⟨cost, sq, by linarith only [branch, spare hn, small],
    by linarith only [branch, cy, spare hn]⟩

end Six.LatePayment
