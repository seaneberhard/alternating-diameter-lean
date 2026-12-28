import Six.CycleTiny
import Six.CycleResidual

/-! A shorter pair radius improves the unconditional exponent.
Paper.tex lines 211–219 and 376–384. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt
open Diameter250 Diameter250.Faster Diameter250.Faster.Independent
namespace Six.CycleSharper

theorem general : RealBound (101498/10000) := by
  apply uniform_real (by norm_num)
  have supply := CycleTiny.tiny_eventually
  unfold CycleTiny.TinySupply at supply
  filter_upwards [eventually_room,CycleResidual.inputs,supply,PairStart.witness,
    CycleMain.witness_bound] with n hn get grow make finish
  intro S gen
  rcases le_or_gt (diam S) ((n:ℝ)^(9879/1000:ℝ)) with done|hard
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have huge : (n:ℝ)^5 < diam S := by
    rw [←rpow_natCast]
    exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) hard
  have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt huge
  have reach := CycleTiny.transport hn gen (grow gen large) (get gen hard).sep
  have wit := make gen huge (by norm_num) (by norm_num) reach
  have h := finish gen (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) wit
  rwa [← rpow_add hn.pos,show (838910:ℝ)/100000+(16082/10000+15250/100000) = 101498/10000 by norm_num] at h

end Six.CycleSharper
end
