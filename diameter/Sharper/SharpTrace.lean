import SharpSpectral
import SharpAdded

/-! # Shortening the auxiliary trace estimate to the next tuple level -/
noncomputable section
open Real Equiv Equiv.Perm GroupDiameter Finset
namespace Diameter250.Faster.Independent.SharpClimb
variable {n t h v : ℕ} {ν : Law (Perm (Fin n))}

lemma shortened (past : PastThreshold n t) (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples v (ν^10000000) ≤ 1+99999999/100000000 + exp (-(t/10^19)) * fixedTuples (10000000*h) (ν^10000000) := by
  have vo := step.le
  have sz := step.size
  have tv := step.up
  have each (k : ℕ) (hk : k ∈ Icc 1 n) :
      (v.choose k:ℝ) * levelTrace k (ν^10000000) ≤
        99999999/100000000 * (t.choose k * levelTrace k (ν^9999999)) +
        exp (-(t/10^19)) * ((10000000*h).choose k * levelTrace k (ν^10000000)) := by
    have before := (pd.pow 9999999).levelTrace_nonneg k
    have after := (pd.pow 10000000).levelTrace_nonneg k
    rcases le_total (4*k) t with low|high
    · exact le_add_of_le_of_nonneg
        (low_power pd (by omega) mixes low (mem_Icc.mp hk).1 tv.le (by omega)) (by positivity)
    have bound := Diameter250.Fast.shrink (ℓ:=10000000*h) (by have := past.two_le;omega) high (by omega)
      (by push_cast;exact step.gap : (v:ℝ)+t/10^18 ≤ ↑(10000000*h))
    exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right bound after).trans (mul_assoc ..).le)
  have total := Finset.sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← mul_sum] at total
  rw [fixedTuples_eq_sum_levels (by omega)] at mixes ⊢
  rw [fixedTuples_eq_sum_levels (by omega)]
  linarith only [total,mul_le_mul_of_nonneg_left mixes (by positivity : (0:ℝ) ≤ 99999999/100000000),
    Real.exp_pos (-(t/10^19:ℝ))]

lemma pd_step (hn : Room n) (past : PastThreshold n t) (ready : Ready n t)
    (step : Jump n t v h) (third : 3*t ≤ n)
    (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2) :
    fixedTuples v (ν^10000000) ≤ 2 := by
  have tp := past.t_pos
  apply (shortened past step third pd mixes).trans
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (added hn past ready step third pd mixes) (Real.exp_pos _).le)).trans
  rw [Real.exp_neg]
  have many : (100000000:ℝ) ≤ t := by
    linarith only [ample hn past ready, hn.L]
  field_simp
  linarith only [many]


end Diameter250.Faster.Independent.SharpClimb
