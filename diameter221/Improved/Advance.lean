import Improved.Rotation

/-!
# Disposing of all degrees
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

namespace Scene
variable (o : Scene S r)
include o

lemma finish {j : ℕ} (s : Build.Spin (log (n:ℝ)) (log (o.d:ℝ)) 40 j) :
    Found S o.d := by
  obtain ⟨T,W,b⟩ := o.run s le_rfl
  obtain ⟨p,c⟩ := o.location b
  have h := abs_le.mp (c.trans (fees_bound s le_rfl))
  have e := abs_le.mp s.final_angle
  have z : log (expected W o.d) ≤ 41 := by linarith only [h.2,e.2]
  apply b.toReady.finish o.tall (by linarith only [s.length,o.tall.plus])
  refine ⟨?_,?_,?_⟩
  · have k : 20*(W.card:ℝ) ≤ n := by
      rw [←log_le_log_iff (mul_pos (by norm_num) b.positive) o.tall.pos,
        log_mul (by norm_num) b.positive.ne']
      rw [expected,log_mul b.positive.ne' (div_pos o.dp o.tall.pos).ne',
        log_div o.dp.ne' o.tall.pos.ne'] at z
      linarith only [z,s.low,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20)]
    exact_mod_cast k
  · rw [Q,←Real.exp_neg,←Real.le_log_iff_exp_le p]
    linarith only [h.1,e.1]
  rw [Q,←Real.log_le_iff_le_exp p]
  linarith only [z]

theorem found : Found S o.d := by
  rcases le_or_gt (o.d:ℝ) Q with l|l
  · exact o.small l
  rcases le_or_gt (log (n:ℝ)) (log (o.d:ℝ)+80) with h|h
  · exact o.dense h
  have q := Real.log_lt_log Q_pos l
  rw [Q,Real.log_exp] at q
  obtain ⟨j,s⟩ := Build.spin (by norm_num : (30:ℝ) ≤ 40)
    (by linarith only [q] : 2*40 < log (o.d:ℝ))
    (by linarith only [h] : log (o.d:ℝ)+2*40 < log (n:ℝ))
  exact o.finish s

theorem impossible (esc : Escape S) : False := by
  obtain ⟨T,W,a,b,c⟩ := o.found
  exact o.diag.impossible o.rad o.shifts esc o.sample a b c

end Scene

end Diameter250.Initial
