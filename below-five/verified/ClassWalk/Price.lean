import ClassWalk.Words

/-!
# Pricing the walk in the first normal closure
-/
open Finset Real Filter WeightedTree Ten.Law Ten.Reload
open Babai.Alt Ten.Passage.Chain Ten.Passage.Chain.Residual
open scoped Classical
noncomputable section
namespace ClassWalk
variable {n r : ℕ} {H : Subgroup (A n)} {T : Finset (A n)} {d : Gauge (A n)}

structure Allowance (n : ℕ) : Prop where
  one : 1 ≤ (n:ℝ)
  bound : steps n 0.15 ≤ n
  price : ∀ T : Finset (A n), T.card ≤ steps n 0.037+1 →
    (time T (steps n 0.15):ℝ)*(n:ℝ)^(0.312:ℝ) ≤ (n:ℝ)^(0.96:ℝ)

theorem allowance : ∀ᶠ n : ℕ in atTop, Allowance n := by
  filter_upwards [eventually_ge_atTop 1, shiftPower (by norm_num : (0.15:ℝ)<1) 3,
    shiftPower (by norm_num : (0.949:ℝ)<0.96) 1297] with n one small slack
  have u : 1 ≤ (n:ℝ) := by exact_mod_cast one
  have np := zero_lt_one.trans_le u
  have b := upperSteps u (by norm_num : (0:ℝ) ≤ 0.15)
  rw [rpow_one] at small
  refine ⟨u,by exact_mod_cast b.trans small,?_⟩
  intro T h
  have t : (T.card:ℝ) ≤ 4*(n:ℝ)^(0.037:ℝ) := by
    have f : (T.card:ℝ) ≤ steps n 0.037+(1:ℝ) := by exact_mod_cast h
    linarith only [f,upperSteps u (by norm_num : (0:ℝ) ≤ 0.037),
      one_le_rpow u (by norm_num : (0:ℝ) ≤ 0.037)]
  have e : (time T (steps n 0.15):ℝ) ≤ 1297*(n:ℝ)^(0.637:ℝ) := by
    unfold time
    push_cast
    calc
      _ ≤ 4*(4*(n:ℝ)^(0.037:ℝ))*(3*(n:ℝ)^(0.15:ℝ))^4+(n:ℝ)^(0.637:ℝ) := by
        have := one_le_rpow u (by norm_num : (0:ℝ) ≤ 0.637)
        gcongr
      _ = _ := by
        rw [show (0.637:ℝ)=0.037+0.15*(4:ℕ) by norm_num,rpow_add np,
          rpow_mul_natCast (by positivity)]
        ring
  apply le_trans _ slack
  rw [show (0.949:ℝ)=0.637+0.312 by norm_num,rpow_add np,←mul_assoc]
  exact mul_le_mul_of_nonneg_right e (by positivity)
end ClassWalk
end
