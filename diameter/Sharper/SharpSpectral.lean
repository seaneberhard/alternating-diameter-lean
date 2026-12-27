import SharpThin

/-! # Summing the consecutive-power comparison over all low levels -/
noncomputable section
open Finset Equiv Real GroupDiameter Matrix UnitaryRep YoungDiagram
namespace Diameter250.Faster.Independent.SharpClimb
variable {k v t n : ℕ} {ν : Law (Perm (Fin n))}

lemma ratio_trace {M : Type} [Fintype M] [DecidableEq M]
    (V : UnitaryRep (Perm (Fin n)) M) (pd : PositiveDefinite ν)
    (low : 4*k ≤ t) (hk : 1 ≤ k) (larger : t ≤ v) (top : 100000000*v ≤ 100000006*t)
    (cost : (t.choose k:ℝ)*tr V (ν^9999999) ≤ 1) :
    (v.choose k:ℝ)*tr V (ν^10000000) ≤ 99999999/100000000*((t.choose k:ℝ)*tr V (ν^9999999)) := by
  have e (s : ℕ) : tr V (ν^s) = ∑ i, (pd V).1.eigenvalues i ^ s := by
    rw [tr,map_pow,(pd V).1.sum_eigenvalues_pow]
    rfl
  rw [e,Finset.mul_sum] at cost
  rw [e,e,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun i hi => ratio_bound low hk larger top ((pd V).eigenvalues_nonneg _)
    ((single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      ((pd V).eigenvalues_nonneg j) 9999999)) hi).trans cost)

theorem low_power (pd : PositiveDefinite ν) (ht : 2*t ≤ n) (mix : fixedTuples t (ν^9999999) ≤ 2)
    (low : 4*k ≤ t) (hk : 1 ≤ k) (larger : t ≤ v) (top : 100000000*v ≤ 100000006*t) :
    v.choose k * levelTrace k (ν^10000000) ≤
      99999999/100000000 * (t.choose k * levelTrace k (ν^9999999)) := by
  have p := pd.pow 9999999
  have cost := p.choose_mul_levelTrace_le ht mix (mem_Icc.mpr ⟨hk,by omega⟩)
  unfold levelTrace at cost ⊢
  rw [Finset.mul_sum] at cost
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro Y hy
  by_cases c : Y.tail.numTableaux = 0
  · simp [c]
  have b : (t.choose k:ℝ) * ((Y.tail.numTableaux:ℝ) * tr (specht n Y) (ν^9999999)) ≤ 1 :=
    (single_le_sum (f:=fun Z : YoungDiagram => (t.choose k:ℝ)*(Z.tail.numTableaux*tr (specht n Z) (ν^9999999)))
      (fun Z _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg Z.tail.numTableaux) (p.tr_nonneg (specht n Z)))) hy).trans cost
  have u := ratio_trace (specht n Y) pd low hk larger top
    ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (p.tr_nonneg _)
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero c))) (Nat.cast_nonneg _)).trans b)
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) Y.tail.numTableaux)]


end Diameter250.Faster.Independent.SharpClimb
