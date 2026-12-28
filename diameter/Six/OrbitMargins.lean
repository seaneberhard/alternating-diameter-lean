import Six.OrbitNear
/-! Precision reserves for fresh-letter estimates, paper.tex lines 949–977. -/
noncomputable section
open Real Diameter250 Babai.Alt
namespace Six.OrbitMargins
variable {n : ℕ} {x y ε : ℝ}
lemma population (hn : Tall n) {f : ℝ} (hf : (n:ℝ)^(0.5054:ℝ) ≤ f) :
    100 ≤ (n:ℝ)^(-0.01:ℝ) * (f^2 / n) := by
  have lo : 100 ≤ (n:ℝ)^(0.0008:ℝ) := by
    rw [rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hn.long]) (Real.add_one_le_exp _)
  refine lo.trans ?_
  calc
    _ = (n:ℝ)^(-0.01:ℝ) * (((n:ℝ)^(0.5054:ℝ))^2 / n) := by
      rw [sq,← rpow_add hn.pos, ← rpow_sub_one hn.pos.ne', ← rpow_add hn.pos]
      congr 1
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hf _) (by positivity)) (by positivity)

structure Margin (n : ℕ) (ε : ℝ) : Prop where
  pos : 0 ≤ ε
  cap : ε ≤ 1
  tiny : 100000*(n:ℝ)⁻¹ ≤ ε

theorem margin (hn : Tall n) {c : ℝ} (lo : -0.18 ≤ c) (hi : c ≤ 0) :
    Margin n ((n:ℝ)^c) := by
  refine ⟨by positivity,rpow_le_one_of_one_le_of_nonpos hn.one.le hi,?_⟩
  rw [← Real.rpow_neg_one]
  have h : 100000 ≤ (n:ℝ)^(0.82:ℝ) := by
    rw [rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hn.long]) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^(-1:ℝ))).trans ?_
  rw [← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo])

namespace Margin

variable (m : Margin n ε)
include m

lemma below : 1-ε/10000 ≤ (1-(n:ℝ)⁻¹)^2 := by
  linarith only [sq_nonneg ((n:ℝ)⁻¹),m.tiny,m.pos]

lemma above : (1+(n:ℝ)⁻¹)^2 ≤ 1+ε/10000 := by
  have one : (n:ℝ)⁻¹ ≤ 1 := by linarith only [m.tiny,m.cap]
  have p : 0 ≤ (n:ℝ)⁻¹ := by positivity
  linarith only [mul_le_mul_of_nonneg_left one p,m.tiny,m.pos]

lemma ratio : (1+(n:ℝ)⁻¹)^2 * (1+ε/1000) ≤ (1-(n:ℝ)⁻¹)^2 * (1+ε/100) := by
  have p := m.pos
  refine (mul_le_mul_of_nonneg_right m.above (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m.below (by positivity))
  linarith only [p,sq_nonneg ε,mul_le_mul_of_nonneg_left m.cap p]

lemma ratio' : (1+(n:ℝ)⁻¹)^2 * (1-ε/100) ≤ (1-(n:ℝ)⁻¹)^2 * (1-ε/1000) := by
  have p := m.pos
  refine (mul_le_mul_of_nonneg_right m.above (by linarith only [m.cap])).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right m.below (by linarith only [m.cap]))
  linarith only [p,sq_nonneg ε,mul_le_mul_of_nonneg_left m.cap p]

lemma left : 0 < (1-(n:ℝ)⁻¹)^2 := lt_of_lt_of_le (by linarith only [m.cap]) m.below

lemma upper (hx : 0 ≤ x) (hc : (1-(n:ℝ)⁻¹)^2 * y ≤ (1+(n:ℝ)⁻¹)^2*((1+ε/1000)*x)) :
    y ≤ (1+ε/100)*x := by
  apply le_of_mul_le_mul_left _ m.left
  rw [← mul_assoc] at hc ⊢
  exact hc.trans (mul_le_mul_of_nonneg_right m.ratio hx)

lemma lower (hx : 0 ≤ x) (hc : (1-(n:ℝ)⁻¹)^2 * ((1-ε/1000)*x) ≤ (1+(n:ℝ)⁻¹)^2*y) :
    (1-ε/100)*x ≤ y := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+(n:ℝ)⁻¹)^2)
  rw [← mul_assoc] at hc ⊢
  exact (mul_le_mul_of_nonneg_right m.ratio' hx).trans hc

end Margin
end Six.OrbitMargins
