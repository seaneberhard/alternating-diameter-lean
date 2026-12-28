import Six.Upstream
import Six.CycleMain

/-! Intermediate exponent using just the ordinary opening. -/
noncomputable section
open Real Filter GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Upstream

theorem of_opening (fresh : ∀ᶠ n : ℕ in atTop, OrbitFresh.Tests n) :
    Faster.RealBound (9.45510:ℝ) := by
  apply Faster.uniform_real (by norm_num)
  filter_upwards [eventually_tall,Initial.eventually_ample,TraceCover.climb,
    basics,fresh,CycleMain.witness_bound] with n ht amp cl init tests wit
  intro S gen
  rcases le_or_gt (diam S) ((n:ℝ)^(6.21999:ℝ)) with done|hard
  · exact done.trans (rpow_le_rpow_of_exponent_le ht.one.le (by norm_num))
  have wd := ordinary_data ht gen hard (init gen hard) tests
  have short := (OnAlt.opening ht amp cl gen hard wd).1.2
  have d := wit gen (rpow_le_rpow_of_exponent_le ht.one.le (by norm_num :
    (85:ℝ)/100 ≤ 1066/1000)) short
  rwa [← rpow_add ht.pos,show (838910:ℝ)/100000+1066/1000 = 9.45510 by norm_num] at d

end Six.Upstream
#print axioms Six.Upstream.of_opening
#print axioms Six.CycleMain.general
