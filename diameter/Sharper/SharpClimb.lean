import SharpPrice
import SharpTrace
import SharpJump

/-!
The consecutive-power argument with powers 9,999,999 and 10,000,000.
The additive term in the potential absorbs rounding at every step.
-/
noncomputable section
open Real Equiv GroupDiameter
namespace Diameter250.Faster.Independent.SharpClimb
variable {n t v h m : ℕ} {ν : Law (Perm (Fin n))}

lemma lift_power (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n) (pd : PositiveDefinite ν)
    (mix : Mixes (ν^m) t) : Mixes (ν^(longer m)) v := by
  let k := (m+9999998)/9999999
  have before : Mixes (ν^(k*9999999)) t := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m ≤ k*9999999 by unfold k;omega)
    rw [hj,pow_add]
    exact mix.mul_right _
  have old := before.collisions_le
  rw [Diameter250.Fast.collision_power pd, pow_mul] at old
  have vo := step.le
  have vs := step.size
  refine ⟨by omega,?_⟩
  rw [longer,Diameter250.Fast.collision_power pd, mul_comm 10000000,pow_mul]
  exact pd_step hn past ready step third ((pd.pow 2).pow k) old

theorem climb {t : ℕ} (hn : Room n) (past : PastThreshold n t)
    (ready : (8/100:ℝ) * log (n:ℝ) ≤ log (t:ℝ)) (m : ℕ) :
    ∃ q : ℕ, log ((q:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) +
        2000002/1000000 * log (n:ℝ) * (log (log n) - log (log t)) ∧
      ∀ ν : Law (Perm (Fin n)), PositiveDefinite ν → Mixes (ν^m) t → Mixes (ν^q) (n/3) := by
  by_cases third : 3*t ≤ n
  · obtain ⟨v,h,step⟩ := exists_jump hn past ready
    have more := step.up
    have top : v ≤ n := by have := step.le; have := step.size; omega
    have next_ready : Ready n v := le_trans ready (log_le_log past.t_pos (Nat.cast_le.mpr more.le))
    obtain ⟨q,hq,rest⟩ := climb (t:=v) hn (past.mono more.le top) next_ready (longer m)
    refine ⟨q, ?_,fun ξ pd hξ => rest _ pd (lift_power hn past ready step third pd hξ)⟩
    have inc := (div_le_iff₀ (by have := hn.plus;positivity : (0:ℝ) < 10^14*log (n:ℝ))).mp
      (show 4999997/(10^14*log (n:ℝ)) ≤ log (log v) - log (log t) by linarith only [step.progress])
    linarith only [hq,inc,next_price m]
  refine ⟨m,?_,fun _ _ u => u.mono (by omega)⟩
  exact le_add_of_nonneg_right (mul_nonneg (by have := hn.plus;positivity)
    (sub_nonneg.mpr (log_le_log (zero_lt_one.trans_le past.one_le_log_t) past.log_le)))
termination_by n-t
decreasing_by omega


end Diameter250.Faster.Independent.SharpClimb
