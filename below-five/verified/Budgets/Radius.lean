import Budgets.Sizes

/-!
# Cost of the batch histories

The enlargement factor is at most 34 log n. Since the number of
batches is bounded by a strictly sublinear power of log n, the
total enlargement fits any fixed positive power of n. This lets us
use half of the available exponent for the initial ball.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual ShortNormal FromSeed WeightedTree Pinned
open scoped Classical
noncomputable section
namespace BatchCost
variable {n : ℕ} {δ β σ C : ℝ}

namespace Sizes
variable (s : Sizes n)
include s

theorem radix_bound : (radix n:ℝ) ≤ 34*log (n:ℝ) := by
  have p := s.far.pos
  have h : (reach n:ℝ) ≤ 16*log (n:ℝ) := Nat.floor_le (by positivity)
  unfold radix
  push_cast
  linarith only [h,s.far.large]

theorem log_radix : log (radix n:ℝ) ≤ 2*log (log (n:ℝ)) := by
  have p : 0 < (radix n:ℝ) := by exact_mod_cast (radix_pos (n:=n))
  apply le_trans (log_le_log p s.radix_bound)
  rw [log_mul (by norm_num) s.far.pos.ne']
  linarith only [s.far.high,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<34)]

theorem multiplier (slack : log (log (n:ℝ)) ≤ (δ/16)*(log (n:ℝ))^(0.0008:ℝ)) :
    (radix n:ℝ)^(j n) * (n:ℝ)^(δ/2) ≤ (n:ℝ)^δ := by
  have p := zero_lt_one.trans_le s.one
  have c : 0 < (radix n:ℝ) := by exact_mod_cast (radix_pos (n:=n))
  have t : (j n:ℝ) ≤ 4*log (n:ℝ)^(0.9992:ℝ) := by
    unfold j a
    push_cast
    linarith only [(s.far.round (by norm_num : (0:ℝ) ≤ 0.9992)).2.2]
  have u : (j n:ℝ)*log (radix n:ℝ) ≤ (δ/2)*log (n:ℝ) := by
    have q := s.far.pos
    calc
      _ ≤ 4*log (n:ℝ)^(0.9992:ℝ)*(2*log (log (n:ℝ))) :=
        mul_le_mul t s.log_radix (log_nonneg (by exact_mod_cast radix_pos (n:=n)))
          (by positivity)
      _ ≤ 4*log (n:ℝ)^(0.9992:ℝ)*(2*((δ/16)*log (n:ℝ)^(0.0008:ℝ))) := by gcongr
      _ = _ := by
        have h : log (n:ℝ)^(0.9992:ℝ)*log (n:ℝ)^(0.0008:ℝ) = log (n:ℝ) := by
          rw [← rpow_add q,show (0.9992:ℝ)+0.0008=1 by norm_num,rpow_one]
        linear_combination δ/2*h
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_rpow p,log_rpow p]
  linarith only [u]

theorem reach_price (low : δ ≤ 0.0005) (spare : 16*log (n:ℝ) ≤ (n:ℝ)^(0.0005:ℝ)) :
    (reach n:ℝ)*(n:ℝ)^δ ≤ (n:ℝ)^(0.001:ℝ) := by
  have p := s.far.pos
  have h : (reach n:ℝ) ≤ 16*log (n:ℝ) := Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_right (h.trans spare) (by positivity : 0 ≤ (n:ℝ)^δ)).trans ?_
  rw [← rpow_add (zero_lt_one.trans_le s.one)]
  exact rpow_le_rpow_of_exponent_le s.one (by linarith only [low])

theorem move_price (low : δ ≤ 0.0005) (spare : 6*log (n:ℝ)^2 ≤ (n:ℝ)^(0.005:ℝ)) :
    2*((((depth n+1)*((depth n+1)*steps n 0.037)):ℕ):ℝ)*(n:ℝ)^δ ≤ Vacancy.radius n := by
  have p := zero_lt_one.trans_le s.one
  have pos := s.far.pos
  have d : (depth n:ℝ)+1 ≤ log (n:ℝ) := by
    linarith only [pos,depth_le s.one s.big]
  have bound := upperSteps s.one (show (0:ℝ) ≤ 0.037 by norm_num)
  push_cast
  calc
    _ ≤ 2*(log (n:ℝ)*(log (n:ℝ)*(3*(n:ℝ)^(0.037:ℝ))))*(n:ℝ)^δ := by gcongr
    _ = 6*log (n:ℝ)^2*(n:ℝ)^(0.037:ℝ)*(n:ℝ)^δ := by ring
    _ ≤ (n:ℝ)^(0.005:ℝ)*(n:ℝ)^(0.037:ℝ)*(n:ℝ)^δ := by gcongr
    _ ≤ _ := by
      rw [← rpow_add p,← rpow_add p]
      exact rpow_le_rpow_of_exponent_le s.one (by linarith only [low])

end Sizes

theorem radix_price (pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (radix n:ℝ)^(j n)*(n:ℝ)^(δ/2) ≤ (n:ℝ)^δ := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.0008)).bound
    (by positivity : 0 < δ/16)
  filter_upwards [sizes,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually h] with n s fee
  apply s.multiplier
  change ‖log (log (n:ℝ))‖ ≤ δ/16*‖log (n:ℝ)^(0.0008:ℝ)‖ at fee
  simpa only [norm_eq_abs,abs_of_nonneg (log_nonneg s.far.large),
    abs_of_nonneg (rpow_nonneg s.far.pos.le _)] using fee

#print axioms radix_price
#print axioms Sizes.move_price
end BatchCost
end
