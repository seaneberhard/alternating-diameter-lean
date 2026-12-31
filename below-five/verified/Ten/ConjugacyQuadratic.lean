import Ten.RelabelDecay
import Ten.PowerGrowth

/-!
# Quadratic contraction for a uniformly relabelled permutation
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X : Type*} [Fintype I] [Fintype X]

def conjSum (w : Perm X) (f : Row I X) : Row I X :=
  fun x => ∑ g, f (relabel g w x)

omit [Fintype X] [Fintype I] in
theorem undo (g w : Perm X) (x : I ↪ X) :
    relabel g w⁻¹ (relabel g w x) = x := by
  unfold relabel
  rw [show act g.symm (I:=I) = (act g).symm by rfl,
    (act g).apply_symm_apply]
  change (act g).symm ((act w).symm (act w (act g x))) = x
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem adjConj (w : Perm X) :
    Adj (conjSum (I:=I) w) (conjSum w⁻¹) := by
  intro f v
  simp only [pair,conjSum,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ)
    (f:=fun (i : I ↪ X) (g : Perm X) => f i * v (relabel g w⁻¹ i))]
  apply sum_congr rfl
  intro g _
  let e : Equiv.Perm (I ↪ X) := ((act g).trans (act w)).trans (act g.symm)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change _ = f (relabel g w x)*v (relabel g w⁻¹ (relabel g w x))
  rw [undo]

theorem pureConj (w : Perm X) (f : Row I X) (hf : Pure f) :
    Pure (conjSum w f) := by
  intro i u h
  simp only [conjSum,sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun g _ => ((hf.relabel g.symm).relabel w).relabel g i u h

theorem stationaryInv (w : Perm X) : stationary w⁻¹ = stationary w := by
  ext x
  simp only [stationary,mem_filter,mem_univ,true_and]
  exact ⟨fun h => (congrArg w h).symm.trans (w.apply_symm_apply x),
    fun h => (congrArg w.symm h).symm.trans (w.symm_apply_apply x)⟩

def centralFactor (X I : Type*) [Fintype X] [Fintype I] :=
  (Fintype.card (Perm X):ℝ)*(4/5:ℝ)^(Fintype.card I)

theorem energyConj (w : Perm X) (move : 10*(stationary w).card ≤ 6*Fintype.card X)
    (small : 1000*Fintype.card I ≤ Fintype.card X)
    {f : Row I X} (hf : Pure f) :
    E (conjSum w f) ≤ (centralFactor X I)^2 * E f := by
  refine supTest (P:=Pure) (adjConj w) (by unfold centralFactor;positivity)
    (pureConj w) (pureConj _) ?_ ?_ hf
  · exact fun _ hp _ hm hM x => supConjugacy w move small x hp hm hM
  · exact fun _ hp _ hm hM x => supConjugacy w⁻¹ (by rwa [stationaryInv]) small x hp hm hM

theorem pairConj (w : Perm X) (move : 10*(stationary w).card ≤ 6*Fintype.card X)
    (small : 1000*Fintype.card I ≤ Fintype.card X)
    {f : Row I X} (hf : Pure f) :
    |∑ g, ∑ x, f x * f (relabel g w x)| ≤ centralFactor X I * E f := by
  have a : ∑ g, ∑ x, f x * f (relabel g w x) = pair f (conjSum w f) := by
    rw [sum_comm]
    simp only [pair,conjSum,mul_sum]
  rw [a]
  apply le_of_sq_le_sq _ (mul_nonneg (by unfold centralFactor;positivity) (nn _))
  rw [sq_abs]
  exact (cs _ _).trans ((mul_le_mul_of_nonneg_left (energyConj w move small hf)
    (nn _)).trans_eq (by ring))

end Ten.Reload
end

#print axioms Ten.Reload.energyConj
#print axioms Ten.Reload.pairConj
