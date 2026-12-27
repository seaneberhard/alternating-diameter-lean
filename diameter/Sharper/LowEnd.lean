import LowClimb
import Faster.Main

/-! Terminal cost for a true level law, using LowClimb and
the cover argument from Improved/FastEnd. -/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.LowClimb
variable {n t : ℕ} {a p : ℝ}

lemma factor_count (past : PastThreshold n t) (ha : 0 < a)
    (hl : a * log (n:ℝ) ≤ log (t:ℝ)) {q : ℕ}
    (steps : log ((q:ℝ)+10^14) ≤ log ((↑(1:ℕ):ℝ)+10^14) +
        2000002/1000000 * log (n:ℝ) * (log (log n) - log (log t))) :
    (q:ℝ) ≤ 100000000000001*(n:ℝ)^(2000002/1000000 * log (1/a)) := by
  have l := past.log_n_pos
  have diff : log (log n) - log (log t) ≤ log (1/a) := by
    rw [one_div, log_inv]
    have b := log_le_log (mul_pos ha l) hl
    rw [log_mul ha.ne' l.ne'] at b
    linarith only [b]
  apply le_trans (show (q:ℝ) ≤ (q:ℝ)+10^14 by linarith)
  rw [← log_le_log_iff (by positivity) (by have := past.n_pos;positivity),
      log_mul (by norm_num) (rpow_pos_of_pos past.n_pos _).ne',log_rpow past.n_pos]
  rw [show (↑(1:ℕ):ℝ)+10^14=100000000000001 by norm_num] at steps
  linarith only [steps,mul_le_mul_of_nonneg_left diff l.le]

theorem end_cost_quick {b : ℝ} (ha : 1/1000 ≤ a)
    (hb : 2000002/1000000 * log (1/a) + 1/10000 ≤ b)
    (lo : 10001/10000 ≤ b) (hp : (10001/10000+b)/2+1/10000 ≤ p) :
    ∀ᶠ n : ℕ in atTop, EndCost n a p := by
  obtain ⟨m,_,C,whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,absorb (100000000000001*(m:ℝ)) (by norm_num : (0:ℝ)<1/10000),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn small big
  intro t S r gen hr past hl level
  have ready : Ready n t := by
    unfold Ready
    linarith only [hl,mul_le_mul_of_nonneg_right ha hn.plus.le]
  obtain ⟨q,hq,all⟩ := climb hn past ready 1
  obtain ⟨-,μ,mixes⟩ := level
  have ht := past.two_le
  have hs := hn.size
  have m0 := liftLaw_mixes past.le (precision_lt (by omega) (by omega)).le mixes
  let η := symmetrize (liftLaw μ)^q
  have m1 : Mixes η (n/3) := all _ (positiveDefinite_symmetrize _) (by rw [pow_one];exact Walk.mix_symm m0)
  have u := whole n (by have := hn.size;omega) (List.replicate m η)
    (by intro ν hν;rw [(List.mem_replicate.mp hν).2];exact m1) (by simp)
  rw [List.prod_replicate] at u
  unfold η at u
  rw [←pow_mul] at u
  apply Walk.cover hn gen hr (fun _ hg => liftLaw_support μ hg) u
    ((div_lt_one hn.pos).mpr big) _ lo hp
  have num := factor_count past (lt_of_lt_of_le (by norm_num) ha) hl hq
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right num (Nat.cast_nonneg m)).trans
  rw [mul_comm 100000000000001, mul_assoc]
  apply (mul_le_mul_of_nonneg_left small (by positivity)).trans
  rw [←rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le hb


end Diameter250.Faster.Independent.LowClimb
end
