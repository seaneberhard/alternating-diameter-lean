import Improved.RotationCost

/-!
# The three-letter obstruction is impossible

The preliminary law only needs to answer three queries. A relabelling
may be used to grow some sets, intersect others, and do the final test
for still other pairs.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

open Build
namespace Data
variable (c : Data S)

include c in
theorem impossible (esc : Escape S) : False := by
  rcases le_or_gt (log (c.d:ℝ)) 80 with h|h
  · exact c.low esc h
  rcases le_or_gt (log (n:ℝ)) (log (c.d:ℝ)+80) with l|l
  · exact c.central esc l
  obtain ⟨i,b⟩ := spin (by norm_num : (30:ℝ) ≤ 40)
    (by linarith only [h] : 2*40 < log (c.d:ℝ))
    (by linarith only [l] : log (c.d:ℝ)+2*40 < log (n:ℝ))
  have t := c.tall.pos
  have p := zero_lt_one.trans_le c.pos
  have e := abs_le.mp b.final_angle
  let s := exp (place (log (n:ℝ)) (log (c.d:ℝ)) i)
  have s0 : 0 < s := exp_pos _
  have z : log (s*((c.d:ℝ)/n)) =
      place (log (n:ℝ)) (log (c.d:ℝ)) i + log (c.d:ℝ) - log (n:ℝ) := by
    rw [log_mul s0.ne' (div_pos p t).ne',log_div p.ne' t.ne',show log s = place (log (n:ℝ)) (log (c.d:ℝ)) i from log_exp _]
    ring
  have f := c.rotate b le_rfl
  apply f.conclude esc (by linarith only [b.length,c.tall.plus]) (modest b le_rfl) s0
  · change 40*s ≤ n
    rw [←log_le_log_iff (by positivity) t,log_mul (by norm_num) s0.ne',show log s = place (log (n:ℝ)) (log (c.d:ℝ)) i from log_exp _]
    linarith only [h,e.2,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 40)]
  · rw [←Real.le_log_iff_exp_le (mul_pos s0 (div_pos p t)),z]
    linarith only [e.1]
  rw [←Real.log_le_iff_le_exp (mul_pos s0 (div_pos p t)),z]
  linarith only [e.2]

end Data

end Diameter250.Initial.Tri
