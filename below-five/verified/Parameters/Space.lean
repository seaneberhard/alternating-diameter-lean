import Parameters.Counts
import OrderJoin.Large

/-!
# Enough room for the cycles that force large order
-/
open Real
noncomputable section
namespace JoinScale.Far
variable {L : ℝ} (s : Far L)
include s

theorem t_bounds : 3*L ≤ t L ∧ (t L:ℝ) ≤ 4*L := by
  have p := s.pos
  exact ⟨Nat.le_ceil _,by
    unfold t
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 3*L by positivity),s.large]⟩

theorem space : TwoReadings.Size (t L) (N L) := by
  have p := s.pos
  have h : 100 ≤ L := by linarith only [s.high,log_le_sub_one_of_pos s.pos]
  have lo : 1 ≤ L^2 := one_le_pow₀ s.large
  have a : 1 < (N L:ℝ) := by linarith only [s.points.1,lo]
  have b' : 7 ≤ (t L:ℝ) := by linarith only [s.t_bounds.1,h]
  have top : (t L:ℝ)+2 ≤ 6*L := by linarith only [s.t_bounds.2,s.large]
  have c : 20*((t L:ℝ)*((t L:ℝ)+2)) < 7*(N L:ℝ) := by
    have e := mul_le_mul s.t_bounds.2 top (by positivity) (by positivity)
    linarith only [e,s.points.1,lo]
  have c' : (2*((t L:ℝ)+2))^3 ≤ (N L:ℝ)^2 := by
    calc
      _ ≤ (2*(6*L))^3 := by gcongr
      _ ≤ (10000*L^2)^2 := by
        linarith only [pow_le_pow_right₀ s.large (by decide : 3 ≤ 4),show 0 ≤ L^3 by positivity]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) s.points.1 _
  exact ⟨by exact_mod_cast a,by exact_mod_cast b',by exact_mod_cast c,by exact_mod_cast c'⟩

theorem order {n : ℕ} (h : 1 ≤ n) (eq : L = log (n:ℝ)) : n < 2^t L := by
  have low : (1:ℝ)/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have lt : (n:ℝ) < (2:ℝ)^t L := by
    have a : 0 < (n:ℝ) := by exact_mod_cast h
    rw [← log_lt_log_iff a (by positivity),log_pow]
    linarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) (t L)),
      s.t_bounds.1,s.pos,eq]
  exact_mod_cast lt

#print axioms space
#print axioms order
end JoinScale.Far
end
