import Improved.Factor

noncomputable section
open Real
namespace Diameter250.Faster.Independent.SharpClimb

def longer (m : ℕ) := 10000000 * ((m + 9999998) / 9999999)

lemma next_price (m : ℕ) :
    log ((longer m:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) + 1/9999999 := by
  have p : (0:ℝ) < m+10^14 := by positivity
  have e : 9999999*((longer m:ℝ)+10^14) ≤ 10000000*((m:ℝ)+10^14) := by
    exact_mod_cast (show 9999999*(longer m+10^14) ≤ 10000000*(m+10^14) by
      rw [show (10:ℕ)^14 = 100000000000000 by norm_num]
      unfold longer
      omega)
  have h : ((longer m:ℝ)+10^14)/(m+10^14) ≤ 10000000/9999999 :=
    (div_le_iff₀ p).mpr (by linarith only [e])
  have q := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < ((longer m:ℝ)+10^14)/(m+10^14) by positivity)
  rw [log_div (by positivity) p.ne'] at q
  linarith only [q,h]


end Diameter250.Faster.Independent.SharpClimb
