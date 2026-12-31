import Parameters.Counts

/-!
# A lower bound for the supply from each new block
-/
open Real
noncomputable section
namespace JoinScale

theorem fact (j : ℕ) : (j:ℝ)*log (j:ℝ)-j ≤ log (j.factorial:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have jp : 0 < (j:ℝ)+1 := by positivity
    have fp : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul jp.ne' fp.ne']
    by_cases eq : j=0
    · subst j
      norm_num
    have p : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero eq
    have upper := log_le_sub_one_of_pos (div_pos jp p)
    rw [log_div jp.ne' p.ne'] at upper
    have gain := mul_le_mul_of_nonneg_right upper p.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ p.ne'] at gain
    linarith only [gain,ih]

theorem Far.offer {L : ℝ} (s : Far L) : A L ≤ log ((k L).factorial:ℝ) := by
  have h := log_le_log (rpow_pos_of_pos s.pos _) s.k_bound.1
  rw [log_rpow s.pos] at h
  have slack : 1.98*log L ≤ log (k L:ℝ)-1 := by linarith only [s.high,h]
  refine le_trans ?_ (fact _)
  unfold A
  linarith only [mul_le_mul_of_nonneg_right slack (Nat.cast_nonneg (α:=ℝ) (k L))]

#print axioms Far.offer
end JoinScale
end
