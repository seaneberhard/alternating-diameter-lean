import Six.RouteGiven
import Six.NestTailSingle

/-!
# A common loss allowance for the fresh walks

Paper.tex lines 968–977 and 2663–2673. The floor in M still accommodates
all exposed letters. The per-query price includes both the short cycles
and the neighbours of earlier assignments in NestTailSingle.charge.
-/

noncomputable section
namespace Six.RouteEpsilon
open Real Diameter250 Babai.Alt

variable {n : ℕ}

def M (n : ℕ) := ⌊(n:ℝ)^(0.0749:ℝ)⌋₊
def eps (n : ℕ) := (n:ℝ)^(-0.1909:ℝ)

theorem upper (n : ℕ) : (M n:ℝ) ≤ (n:ℝ)^(0.0749:ℝ) :=
  Nat.floor_le (by positivity)

theorem size (hn : Room n) : M n < n := by
  apply Nat.cast_lt (α := ℝ) |>.mp
  refine (upper n).trans_lt ?_
  simpa using rpow_lt_rpow_of_exponent_lt hn.one (by norm_num : (0.0749:ℝ) < 1)

private theorem logs (hn : Room n) :
    1000000 * log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
  have h8 : 1000000 ≤ log (n:ℝ)^8 :=
    (show 1000000 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  rw [show (10:ℕ) = 8+2 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)

theorem loss (hn : Room n) (w : A n)
    (hs : NestSquare.fixed (w.val^2) < (n:ℝ)^(0.809:ℝ)) :
    ((NestTailSingle.short w.val).card:ℝ) + 4*(M n:ℝ) ≤ eps n * ((n:ℝ)-M n) := by
  have h0 : ((NestTailSingle.short w.val).card:ℝ) ≤ (n:ℝ)^(0.809:ℝ) := hs.le
  have hm := (upper n).trans (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (0.0749:ℝ) ≤ 0.809))
  have he : eps n ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn.one.le (by norm_num)
  have h6 : 6 * (n:ℝ)^(0.809:ℝ) ≤ eps n * (n:ℝ) := by
    unfold eps
    rw [← rpow_add_one hn.pos.ne']
    refine (mul_le_mul_of_nonneg_right
      (by linarith only [RouteLayer.spare hn] : 6 ≤ log (n:ℝ)^10) (by positivity)).trans ?_
    exact hn.power (by norm_num)
  linarith only [h0, hm, h6, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (M n))]

theorem product (hn : Room n) :
    (M n:ℝ) * eps n ≤ RouteLate.eta n / (160000 * log (n:ℝ)^2) := by
  have hl := hn.plus
  have he : 0 ≤ eps n := (rpow_pos_of_pos hn.pos _).le
  refine (mul_le_mul_of_nonneg_right (upper n) he).trans ?_
  unfold eps RouteLate.eta
  rw [← rpow_add hn.pos, le_div_iff₀ (by positivity), mul_comm]
  have hs : 160000 * log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    linarith only [logs hn, sq_nonneg (log (n:ℝ))]
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans (hn.power (by norm_num))

theorem fits (hn : Room n) {h : ℕ} (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ)) :
    100000*(2:ℝ)^h*log (n:ℝ) ≤ (M n:ℝ) := by
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have hs : 200001 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    linarith only [logs hn, hl, le_self_pow₀ hl (by decide : 2 ≠ (0:ℕ))]
  have hn' : 1 ≤ (n:ℝ)^(0.0748:ℝ) := one_le_rpow hn.one.le (by norm_num)
  have hh := (mul_le_mul_of_nonneg_right hs (zero_le_one.trans hn')).trans
    (hn.power (y := 0.0749) (by norm_num))
  have hf : (n:ℝ)^(0.0749:ℝ) < (M n:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [hh, hf, mul_le_mul_of_nonneg_right ht hn.plus.le,
    one_le_mul_of_one_le_of_one_le hl hn']

end Six.RouteEpsilon
