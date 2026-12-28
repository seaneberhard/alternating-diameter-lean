import Six.RouteExitKernel

/-!
# The exact power of the lazy weighted walk

The weighted comparison walk of paper.tex 2117 is PowerBase.W₁.
PowerDamp expects M applied to two symmetric laws. In both slots take
the moving part of this walk. This preserves the single-step law exactly.
-/
noncomputable section
namespace Six.RouteExit
open GroupDiameter Babai.Alt RouteExitKernel

variable {G : Type*} [Group G]

theorem steps_eq_pow (a : Law G) (j : ℕ) : PowerBase.walk a j = a^j := by
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih =>
    rw [PowerBase.walk, ih, pow_succ']
    rfl

theorem moving_symm (a : Law G) : PowerBase.Symm (BuildWalk.moving a) := by
  intro f
  simp only [BuildWalk.moving_ex, inv_inv]
  rw [add_comm (a.ex f)]

theorem step_eq_M (a : Law G) :
    BuildWalk.step a = PowerBase.M (BuildWalk.moving a) (BuildWalk.moving a) := by
  apply Law.ext'
  intro f
  rw [BuildWalk.step_ex, PowerBase.M, BuildWalk.half_ex, BuildWalk.half_ex, Law.ex_pure]
  ring

theorem power_mixes {n t j : ℕ} {b V : Law (A n)} (hn : 1 ≤ n) (ht : t ≤ n)
    (h : PowerBase.Gap (PowerBase.W₁ b V) (Tuples n t) (1/896))
    (budget : 11*(t:ℝ)*Real.log n ≤ (j:ℝ)*(1/896)) :
    (RandomPrefix.asMean ((PowerBase.W₁ b V)^j)).Mixes (Tuples n t) (precision n t) := by
  rw [← steps_eq_pow, PowerBase.W₁, step_eq_M]
  rw [PowerBase.W₁, step_eq_M] at h
  exact PowerDamp.mixes hn ht (moving_symm _) (moving_symm _) (by norm_num) h budget

end Six.RouteExit
