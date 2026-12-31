import Parameters.Space
import Actions.Scales

/-!
# Word costs for the joined action

The initial radius is n^0.05 and the last is at most n^0.0988.
A polynomial in log n for the final order lemma fits comfortably
inside the remaining allowance.
-/
open Real Filter JoinActions
noncomputable section
namespace JoinScale
variable {L : ℝ} {n : ℕ}

def R (n : ℕ) := (n:ℝ)^(0.05:ℝ)

theorem Far.factor_log (s : Far L) : log (factor (w L)) ≤ 0.008 * log L := by
  have h : factor (w L) ≤ L^(0.008:ℝ) := by
    have q : (w L:ℝ) ≤ 2*L^(0.007:ℝ) := (s.round (by norm_num : (0:ℝ) ≤ 0.007)).2.2
    have z := mul_le_mul_of_nonneg_left s.slack (rpow_nonneg s.pos.le (0.007:ℝ))
    rw [← rpow_add s.pos] at z
    norm_num at z
    unfold factor
    linarith only [q,z]
  have p : 0 < factor (w L) := by linarith only [factor_low s.batches]
  exact (log_le_log p h).trans_eq (log_rpow s.pos _)

theorem Far.radius_bound (s : Far L) (hn : 1 ≤ n) (e : L = log (n:ℝ)) :
    radius (w L) (R n) (D L) ≤ (n:ℝ)^(0.0988:ℝ) := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have p : 0 < factor (w L) := by linarith only [factor_low s.batches]
  unfold radius R
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_rpow pn,log_rpow pn,← e]
  linarith only [mul_le_mul_of_nonneg_left s.factor_log
    (Nat.cast_nonneg (α:=ℝ) (D L)),s.log_depth.2,s.pos]

theorem Far.bill (s : Far L) :
    (TwoReadings.budget (t L) (N L):ℝ) ≤ 10^16 * L^8 := by
  have pp := s.pos
  unfold TwoReadings.budget
  push_cast
  calc
    _ ≤ 4*L*(4*L*(2*(2*(10008*L^2)^3+8))) := by
      gcongr
      all_goals first | exact s.t_bounds.2 | exact s.points.2
    _ ≤ _ := by
      linarith only [pow_le_pow_right₀ s.large (by decide : 2 ≤ 8),sq_nonneg L]

theorem eventual_price :
    ∀ᶠ n : ℕ in atTop, let L := log (n:ℝ)
      (TwoReadings.budget (t L) (N L):ℝ)*radius (w L) (R n) (D L) ≤ (n:ℝ)^(0.1:ℝ) := by
  filter_upwards [eventually_far,eventually_ge_atTop 1,
    Ten.Reload.polylog (by norm_num : (0:ℝ) < 0.001) (10^16) 8] with n s hn cost
  dsimp only
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le p
  have pr : 0 ≤ radius (w (log (n:ℝ))) (R n) (D (log (n:ℝ))) := by
    unfold radius R factor
    positivity
  refine (mul_le_mul (s.bill.trans cost) (s.radius_bound hn rfl) pr (by positivity)).trans ?_
  rw [← rpow_add pn]
  exact rpow_le_rpow_of_exponent_le p (by norm_num)

#print axioms eventual_price
end JoinScale
end
