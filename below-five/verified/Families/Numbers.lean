import Families.Products

/-!
# Room for both applications of the recording argument
-/
open Real Finset Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n m q : ℕ} {H K J : Subgroup (A n)} {X : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v : A n} {d : Gauge (A n)} {B R L : ℝ}
local notation "O" => Ten.LocalBreak.orbit

theorem threshold : ∀ᶠ n : ℕ in atTop, Threshold n := by
  filter_upwards [JoinScale.eventually_far,
    logShift (show (2:ℝ) < 2.5 by norm_num) 17,
    logShift (show (3.5:ℝ) < 3.998 by norm_num) 18,
    eventually_ge_atTop 1] with n s a b hn
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p := zero_lt_one.trans_le np
  let L := log (n:ℝ)
  have lp : 0 < L := s.pos
  have r : (reach n:ℝ) ≤ 16*L := Nat.floor_le (by positivity)
  have e : L ≤ L^2 := by simpa using pow_le_pow_right₀ s.large (show 1 ≤ 2 by decide)
  have up : (n:ℝ)*(n:ℝ)^reach n ≤ num n 2.5 := by
    rw [num,← log_le_log_iff (by positivity) (exp_pos _),log_mul p.ne' (by positivity),
      log_pow,log_exp]
    rw [rpow_two] at a
    unfold L at r e lp
    linarith only [mul_le_mul_of_nonneg_right r lp.le,a,e]
  refine ⟨(le_mul_of_one_le_right p.le (one_le_pow₀ np)).trans up,up,?_⟩
  unfold num
  rw [← log_lt_log_iff (by positivity) (exp_pos _),log_mul p.ne' (by positivity),
    log_pow,log_exp,log_exp]
  have u : L ≤ L^(3.5:ℝ) := by
    simpa using rpow_le_rpow_of_exponent_le s.large (show (1:ℝ) ≤ 3.5 by norm_num)
  have z : (reach n:ℝ)*L^(2.5:ℝ) ≤ 16*L^(3.5:ℝ) := by
    refine (mul_le_mul_of_nonneg_right r (rpow_nonneg lp.le (2.5:ℝ))).trans_eq ?_
    rw [mul_assoc,show (3.5:ℝ)=1+2.5 by norm_num,rpow_add lp,rpow_one]
  change L + (reach n:ℝ)*L^(2.5:ℝ) < L^(3.998:ℝ)
  change 18*L^(3.5:ℝ) ≤ L^(3.998:ℝ) at b
  linarith only [z,b,u,lp]

#print axioms threshold
end Families
end
