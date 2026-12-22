import Reduction.ReadInsertBase

/-! Section 9. The numerical choices for three tests in each of two records.
The extra insertion position pays for the rounding down in the training length.
-/
noncomputable section
open Real
namespace Babai.Alt.Reading.Insert

private lemma pair_price {n : ℕ} (hn : Large n) :
    let ω := (1/10000000:ℝ)
    32*((n:ℝ)^(ω/2))^3*(1+log (n:ℝ))^2 ≤ (n:ℝ)^(3*ω) := by
  intro ω
  have np := hn.pos
  have lp := hn.plus
  have logsum : log (1+log (n:ℝ)) ≤ 1 + log (log n) := by
    apply (Real.log_le_log (by positivity : 0 < 1+log (n:ℝ))
      (by linarith only [hn.L] : 1+log (n:ℝ) ≤ 2*log (n:ℝ))).trans
    rw [log_mul (by norm_num) lp.ne']
    exact add_le_add_left log_two_le _
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow,log_rpow np,log_rpow np]
  push_cast
  unfold ω
  linarith only [logsum,hn.small,hn.log,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]

/-- The width and the three costs needed for Sections 9 and 11. -/
theorem insert_budget {n : ℕ} {E Δ : ℝ} (hn : 1 ≤ n) (hL : 10^20 ≤ log (n:ℝ))
    (he : log (n:ℝ) ≤ E) (hd : 0 ≤ Δ) (hc : 10^14*Δ ≤ E) :
    let ω := (1/10000000:ℝ)
    let W := (n:ℝ)^(ω/2)
    let w := (n:ℝ)^(3*ω)
    let t := ⌊E/(100*log (n:ℝ))⌋₊
    1 < W ∧ 0 < w ∧ 32*W^3*(1+log (n:ℝ))^2 ≤ w ∧
      log (2*exp (2*Δ)) ≤ ((t:ℝ)+1)*log W*(1/400) ∧ 150*Δ ≤ 11*E := by
  intro ω W w t
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have size : 10000 ≤ (n:ℝ) := by linarith only [hL,log_le_sub_one_of_pos np]
  have large : Large n := ⟨by exact_mod_cast size,hL⟩
  refine ⟨Real.one_lt_rpow large.one (by unfold ω; norm_num),
    Real.rpow_pos_of_pos np _,pair_price large,?_,by linarith only [hd,hc]⟩
  have p : 0 < 100*log (n:ℝ) := by linarith only [hL]
  have len : E < ((t:ℝ)+1)*(100*log (n:ℝ)) :=
    (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  unfold W ω
  rw [log_mul (by norm_num) (by positivity),log_exp,log_rpow np]
  linarith only [hL,he,hc,len,log_two_le]

#print axioms insert_budget

end Babai.Alt.Reading.Insert
end

