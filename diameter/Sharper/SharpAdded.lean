import SharpCycle
import SharpCost

noncomputable section
open Real Equiv Equiv.Perm GroupDiameter Finset
namespace Diameter250.Faster.Independent.SharpClimb
variable {n t h v : ℕ} {ν : Law (Perm (Fin n))}

lemma added (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples (10000000*h) (ν^10000000) ≤ exp (t/10^19) / t := by
  have h1 := step.up
  have h2 := step.le
  have h3 := step.size
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr (by omega)
  have cost : (n:ℝ)^(2*(↑(10000000*h-t):ℝ)/h) ≤ (t:ℝ)^(9999999/10000000:ℝ) := by
    rw [Real.rpow_def_of_pos hn.pos,Real.rpow_def_of_pos past.t_pos,
      Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [step.cost]
  have slots : t+(10000000*h-t) = 10000000*h := by omega
  have a := cycle_price (j:=10000000*h-t) (h:=h) pd mixes hn.pos
    (by omega) (by omega) (by omega) (by omega)
  rw [slots] at a
  have b : (h.sqrt:ℝ) ≤ (t:ℝ)^(9999999/10000000:ℝ) := by
    apply le_trans _ (rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (show 1 ≤ t by have := past.two_le;omega))
      (by norm_num : (1:ℝ)/2 ≤ 9999999/10000000))
    rw [←Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' h).trans (show h ≤ t by omega)
  apply (a.trans (collapse hn (by positivity))).trans
  apply cost_room hn past ready _ (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [b,cost]


end Diameter250.Faster.Independent.SharpClimb
