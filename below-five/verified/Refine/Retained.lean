import Formation.Step41
import Lifting.LawCorrespondence
import Ten.OpeningTests

/-!
# The trace already obtained by a promotion

The law at the current tuple level supplies a trace for its Gram law.
After undoing the change of units, this trace fits at the same radius
as the test ball. For a volume exit it remains to pay only for the
difference of the two tuple heights.
-/

open Real Filter Equiv Finset Babai.Alt Vtlean.NonVN Diameter250
open Ten.Passage.Chain Ten.Interval Ten.Reload
open scoped Classical
open GroupDiameter
noncomputable section
namespace Six.Retained
open CostSaving Training
variable {n k : ℕ} {q : CostSaving.State} {z : OnAlt.Vector n k}
    {ord : WalkState.Ordinary (A n)}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Ten.Acting (A n) E} {ξ : E} {s c x : ℝ}

private def tableCost {L : Subgroup (Perm (Fin n))} (a : Ten.Acting L E)
    (x : E) (μ : Law L) := a.rmsSq x (StartLaw.asTable μ)

private theorem tableCost_eq {L : Subgroup (Perm (Fin n))} (a : Ten.Acting L E)
    (x : E) (μ : Law L) (I : Fintype L) :
    tableCost a x μ = ∑ g ∈ @Finset.univ L I, μ.mass g * (a.gauge x).dist g ^ 2 := by
  unfold tableCost Ten.Acting.rmsSq
  apply Finset.sum_congr
  · ext g
    simp only [Finset.mem_univ]
  · intro g _
    rfl

/-- Keep track of the actual tuple law at level q.k. -/
theorem onLevel (hn : Room n) (good : Good z ord q)
    (scale : ∀ a, TraceFinal.D z a = (ρ.gauge ξ).dist a / (n:ℝ)^s)
    (bound : M₀*q.r ≤ (n:ℝ)^c) (level : (n:ℝ)^x ≤ q.k) :
    Reached ρ ξ x (cap n (c+s)) := by
  obtain ⟨t,_,tn,kt,μ,sym,_,old,mixes⟩ := good.law
  have cost : OnAlt.Energy z (μ^2) ≤ (2*(0.999*q.r))^2 := by
    have h := AmplifyEnergy.weighted (z:=z) (h:=0) sym sym
    rw [pow_zero,one_mul,Nat.cast_zero] at h
    linarith only [h,old,sq_nonneg (0.999*q.r)]
  refine ⟨t,kt ▸ level,tn,?_⟩
  have upper : ∀ X Y, (StartLaw.asTable (μ^2)).op t X Y ≤ 2/(n.descFactorial t:ℝ) := by
    intro X Y
    apply ((StartLaw.tableMix mixes.top) X Y).2.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    have small : (n:ℝ)^(-0.105*(t:ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn.one.le (by
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    unfold MomentCheapRow.eps
    linarith only [small]
  let W := (2*(0.999*q.r))^2 * ((n:ℝ)^s)^2
  have pay : tableCost ρ ξ (μ^2) ≤ W := by
    rw [tableCost_eq ρ ξ (μ^2) (alternatingGroup.instFintype (Fin n))]
    rw [OnAlt.Energy,TraceFinal.energy_eq] at cost
    simp only [scale,div_pow,← mul_div_assoc,← Finset.sum_div] at cost
    exact (div_le_iff₀ (pow_pos (rpow_pos_of_pos hn.pos s) 2)).mp cost
  obtain ⟨p,tr,price⟩ := startUpper ρ ξ _ upper pay
  refine ⟨p,tr,price.trans ?_⟩
  rw [cap,rpow_add hn.pos,mul_pow]
  have r : 2*(2*(0.999*q.r)) ≤ (n:ℝ)^c :=
    le_trans (by unfold M₀;linarith only [q.hr]) bound
  have pos := q.hr
  unfold W
  rw [← mul_assoc, show (4:ℝ) = 2^2 by norm_num, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r 2) (sq_nonneg _)

end Six.Retained
end

#print axioms Six.Retained.onLevel
