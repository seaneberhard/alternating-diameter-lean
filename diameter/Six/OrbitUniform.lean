import Six.OrbitMargins
import Six.OrbitExpose

/-! Passing a one- or two-path count through the marginal law.
The estimates apply also when the conditioning event has zero mass.
See paper.tex lines 956–977. -/
noncomputable section
open Real Equiv Finset Babai.Alt
open Six.OrbitExpose Six.OrbitMargins

namespace Six.OrbitUniform

variable {n T : ℕ} {B : Finset (A n)} {ε r : ℝ} {P Q : Pair n → Prop}
    (μ : Babai.Law B) (ht : T + 2 ≤ n) (mix : μ.Mixes (Tuples n T) (n:ℝ)⁻¹)

lemma nonneg (P : Pair n → Prop) : 0 ≤ mixed μ P := by
  unfold mixed OrbitCount.event
  exact sum_nonneg fun g _ => by split; exact NestCodes.nonneg μ _; exact le_rfl

include ht mix

theorem upper (m : Margin n ε) (hr : 0 ≤ r) (hP : Exposed T P) (hQ : Exposed T Q)
    (est : uniform P ≤ (1+ε/1000)*r*uniform Q) :
    mixed μ P ≤ (1+ε/100)*r*mixed μ Q := by
  have := m.pos
  have e := conditional μ ht mix hP hQ (by positivity) est
  rw [mul_assoc]
  apply m.upper (mul_nonneg hr (nonneg μ _))
  simpa only [mul_assoc] using e

theorem lower (m : Margin n ε) (hr : 0 ≤ r) (hP : Exposed T P) (hQ : Exposed T Q)
    (est : (1-ε/1000)*r*uniform Q ≤ uniform P) :
    (1-ε/100)*r*mixed μ Q ≤ mixed μ P := by
  have left : 0 ≤ 1-ε/1000 := by linarith only [m.cap]
  have e := conditional_lower μ ht mix hP hQ (mul_nonneg left hr) est
  rw [mul_assoc]
  apply m.lower (mul_nonneg hr (nonneg μ _))
  simpa only [mul_assoc] using e

theorem first (m : Margin n ε) (hr : 0 ≤ r) (hP : Exposed T P)
    (est : (1-ε/1000)*r ≤ uniform P ∧ uniform P ≤ (1+ε/1000)*r) :
    (1-ε/100)*r ≤ mixed μ P ∧ mixed μ P ≤ (1+ε/100)*r := by
  have t := transfer μ ht mix hP
  have i : 0 ≤ (n:ℝ)⁻¹ := by positivity
  have j : (n:ℝ)⁻¹ ≤ 1 := by linarith only [m.tiny,m.cap]
  have e : (1-(n:ℝ)⁻¹)^2 ≤ 1 := by nlinarith only [i,j]
  have f : 1 ≤ (1+(n:ℝ)⁻¹)^2 := one_le_pow₀ (le_add_of_nonneg_right i)
  refine ⟨m.lower hr ?_,m.upper hr ?_⟩
  · exact (mul_le_mul_of_nonneg_left est.1 (sq_nonneg _)).trans
      (t.1.trans (le_mul_of_one_le_left (nonneg _ _) f))
  · exact (mul_le_of_le_one_left (nonneg _ _) e).trans
      (t.2.trans (mul_le_mul_of_nonneg_left est.2 (sq_nonneg _)))

end Six.OrbitUniform
