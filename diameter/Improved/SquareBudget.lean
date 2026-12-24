import Improved.SquareStep

/-!
# Controlling the list size under repeated squaring
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


def reserve (K : ℝ) := 100*K*(largeCost K)^8

lemma reserve_big (hk : 1 ≤ K) : 100 ≤ reserve K := by
  unfold reserve
  have z := one_le_pow₀ (n:=8) (large_ge hk)
  linarith only [one_le_mul_of_one_le_of_one_le hk z]

lemma list_price (hk : 1 ≤ K) :
    (largeCost K * M^2)^4 ≤ reserve K * M^8 := by
  have c := large_ge hk
  have z := pow_le_pow_right₀ (large_ge hk) (show 4 ≤ 8 by decide)
  have h : largeCost K ^ 4 ≤ reserve K := z.trans
    (le_mul_of_one_le_left (by positivity) (by linarith only [hk]))
  apply (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ M ^ 8))
  ring

lemma next_reserve (hk : 1 ≤ K) (h : reserve K * M^8 ≤ t) :
    reserve K * (largeCost K * M^2)^8 ≤ t^2/(72*K) := by
  have kp := zero_lt_one.trans_le hk
  have rp : 0 ≤ reserve K := le_trans (by norm_num) (reserve_big hk)
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
  calc
    _ = (reserve K * M^8)^2 * (72/100) := by unfold reserve;ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)

def turns (n : ℕ) := ⌈4*Real.log (Real.log (n:ℝ))⌉₊

lemma exhaust (h : Tall n) : (n:ℝ) < (2:ℝ)^(2^turns n:ℕ) := by
  have H := h.deep
  have f : 4*log (log (n:ℝ)) ≤ (turns n:ℝ) := Nat.le_ceil (4*Real.log (Real.log (n:ℝ)))
  have d : 2*log (n:ℝ) < (2:ℝ)^turns n := by
    apply (Real.log_lt_log_iff (by have := h.plus;positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) h.plus.ne',Real.log_pow]
    linarith only [H,f,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (turns n))]
  apply (Real.log_lt_log_iff h.pos (by positivity)).mp
  rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [h.plus,d,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (by positivity : (0:ℝ) ≤ 2^turns n)]

end Kit

end Diameter250.Initial.Duo
