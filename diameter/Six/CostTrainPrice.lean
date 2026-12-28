import Six.CostTrainXi
import Mathlib.Tactic.Rify

/-!
The mask coefficient and the final fee comparison, short-conjugates.tex,
lines 1492–1498, 3061–3071 and 3149. Clear denominators only at the last
step, after upper bounds for both coefficients and the training cost.
-/

namespace Six.CostTrainPrice

noncomputable def theta (b s p H G : ℝ) : ℝ :=
  if p = 0.5 then 4.01 ^ (1/G) - 1 else
    ((s + 3.01) / (b - 0.00001)^H) ^ (1/G) - 1

def thetaCheck (b s p H G T : ℕ) : Bool :=
  if p = 5000 then CostTrainPower.check 401 0 (100*b - 1) 0 G T
  else CostTrainPower.check (s+301) 0 (100*b - 1) H G T

theorem base {b : ℕ} (hb : 1 ≤ b) :
    ((100*b-1:ℕ):ℝ)/100000 = (b:ℝ)/1000 - 0.00001 := by
  rw [Nat.cast_sub (by omega : 1 ≤ 100*b)]
  push_cast
  norm_num
  ring

theorem theta_sound {b s p H G T : ℕ} (hb : 1 ≤ b)
    (h : thetaCheck b s p H G T = true) :
    0 < theta (b/1000) (s/100) (p/10000) (H/10) (G/100) ∧
    theta (b/1000) (s/100) (p/10000) (H/10) (G/100) ≤ (T:ℝ)/10000000000 := by
  have heq : (p:ℝ)/10000 = 0.5 ↔ p = 5000 := by
    rw [div_eq_iff (by norm_num), show (0.5:ℝ) * 10000 = 5000 by norm_num]
    exact_mod_cast Iff.rfl
  unfold thetaCheck at h
  unfold theta
  simp only [heq]
  split at h
  next hp =>
    have ht := CostTrainPower.sound h
    rw [ite_eq_left hp]
    simpa only [CostTrainPower.term, pow_zero, mul_one, Nat.cast_zero, zero_div,
      Real.rpow_zero, div_one, show ((401:ℕ):ℝ) / 100 = 4.01 by norm_num] using ht
  next hp =>
    have ht := CostTrainPower.sound h
    have hs : ((s+301:ℕ):ℝ)/100 = (s:ℝ)/100 + 3.01 := by push_cast; norm_num; ring
    rw [ite_eq_right hp]
    simpa only [CostTrainPower.term, pow_zero, mul_one, base hb, hs] using ht


def check (c p t T X Z : ℕ) : Bool := decide (
  p ≤ 10*c ∧ X < 650000000 ∧
  (2+t)*T*1000000000 + X * (1000000000 + 201500*(10*c-p) + Z) < 9970000000000000000)

theorem sound {c p t T X Z : ℕ} {θ ξ z : ℝ}
    (h : check c p t T X Z = true)
    (hθ : θ ≤ (T:ℝ)/10000000000) (hξ : 0 < ξ) (hξ' : ξ ≤ (X:ℝ)/10000000000)
    (hz : z ≤ (Z:ℝ)/1000000000) :
    ξ < 0.065 ∧ (2+(t:ℝ))*θ + ξ*(1 + 2.015 * ((c:ℝ)/1000 - p/10000) + z) < 0.997 := by
  unfold check at h
  obtain ⟨hp, hx, hcost⟩ := of_decide_eq_true h
  have hc := (Nat.cast_lt (α := ℝ)).mpr hcost
  push_cast [Nat.cast_sub hp] at hc
  rify at hp hx
  refine ⟨by linarith only [hx, hξ'], ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hθ (show 0 ≤ 2+(t:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hz hξ.le
  have h₃ := mul_le_mul_of_nonneg_right hξ'
    (show 0 ≤ 1 + 2.015 * ((c:ℝ)/1000 - p/10000) + (Z:ℝ)/1000000000 from
      by linarith only [hp, Nat.cast_nonneg (α := ℝ) Z])
  linarith only [hc, h₁, h₂, h₃]

end Six.CostTrainPrice
