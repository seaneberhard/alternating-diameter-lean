import VariableRows

/-! The movement and diagonal estimates for a weighted law in a word ball. -/

noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Diameter250.Faster.Independent.WeightedMove

variable {n u : ℕ} {S : Finset (A n)} {R : ℝ} {b : Law (A n)}

theorem moving_nat (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (supp : b.support ⊆ ball S R) :
    ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      n ≤ 5 * (h⁻¹ * g).val.support.card := by
  intro g hg h hh diff
  rw [two_mul] at len
  have bound := mem_ball_mul hR hR (mem_ball_inv (supp hh)) (supp hg)
  exact (move (h⁻¹ * g) (ball_mono len bound)
    (fun e => diff (inv_mul_eq_one.mp e).symm)).le

theorem moving (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (supp : b.support ⊆ ball S R) :
    ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹ * g).val.support.card : ℝ) := by
  intro g hg h hh diff
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5), mul_comm]
  exact_mod_cast moving_nat move hR len supp g hg h hh diff

/-- For at most n^u occupied fibres, a bound on each source atom
suffices to make the probability of exact resampling at most 1/6. -/
theorem matching {m K x : ℝ} (hn : 2 ≤ n) (hm : m ≤ exp (-K/10))
    (hu : (u : ℝ) ≤ (n:ℝ)^x/(30*log (n:ℝ))) (hx : (n:ℝ)^x ≤ K)
    (hK : 30 ≤ K) : (n:ℝ)^u * m ≤ 1/6 := by
  have one : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have lp := Real.log_pos one
  have budget := (le_div_iff₀ (by positivity : 0 < 30 * log (n:ℝ))).mp hu
  have six : (6:ℝ) ≤ exp 2 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h : (5:ℝ)/2 ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact (show (6:ℝ) ≤ 5/2 * (5/2) by norm_num).trans
      (mul_le_mul h h (by norm_num) (Real.exp_pos _).le)
  calc
    _ ≤ (n:ℝ)^u * exp (-K/10) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = exp ((u:ℝ)*log (n:ℝ) + -K/10) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans one)]
    _ ≤ exp (-2) := Real.exp_le_exp.mpr (by linarith only [budget,hx,hK])
    _ ≤ 1/6 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) six


end Diameter250.Faster.Independent.WeightedMove
end
