import Six.NestRuns
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-! Geometric sum for the coincidence runs of two distinct continuations.
The unique one-hit pattern has no multiplicity loss. Paper.tex lines 972–975. -/
noncomputable section
namespace Six.OrbitRunsPrice
open Six.NestRuns Classical Finset

variable {n L : ℕ}

private lemma geometric {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) (m : ℕ) :
    ∑ j ∈ range m, x^j ≤ 2 := by
  have nn : 0 ≤ ∑ j ∈ range m, x^j := sum_nonneg fun j _ => pow_nonneg hx j
  linarith only [geom_sum_mul x m, pow_nonneg hx m, mul_le_mul_of_nonneg_right h nn]

theorem pay (hn : 1 ≤ n) (S : Finset (Reln L)) (p q : ℕ)
    (valid : ∀ R ∈ S, Valid p q R) (small : (2*((L:ℝ)+1))^4/n ≤ 1/2) :
    (∑ R ∈ S, 1/(n:ℝ)^(hits R)) ≤ (1 + 2*(2*((L:ℝ)+1))^12/n) * (n:ℝ)⁻¹ := by
  let A := 2*((L:ℝ)+1)
  let x := A^4/n
  let m := S.sup hits
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ap : 0 ≤ A := by unfold A; positivity
  have hmap : ∀ R ∈ S, hits R ∈ range (m+1+1) := by
    intro R hR
    have e : hits R ≤ m := le_sup hR
    exact mem_range.mpr (by omega)
  have zero : (S.filter fun R => hits R = 0) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro R hR
    obtain ⟨hr,e⟩ := mem_filter.mp hR
    have := (valid R hr).pos
    omega
  have bound (b : ℕ) := NestRuns.count (S.filter fun R => hits R = b) p q b
    (fun R hR => ⟨valid R (mem_filter.mp hR).1,(mem_filter.mp hR).2⟩)
  have one : ((S.filter fun R => hits R = 1).card:ℝ) * (1/(n:ℝ)) ≤ (n:ℝ)⁻¹ := by
    have e : ((S.filter fun R => hits R = 1).card:ℝ) ≤ 1 := by
      exact_mod_cast (show _ ≤ 1 by simpa using bound 1)
    simpa only [one_div,one_mul] using mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 1/(n:ℝ))

  have term (j : ℕ) : ((S.filter fun R => hits R = j+1+1).card:ℝ) *
      (1/(n:ℝ)^(j+1+1)) ≤ A^12/(n:ℝ)^2 * x^j := by
    have e := bound (j+1+1)
    rw [ite_eq_right (by omega)] at e
    have r : ((S.filter fun R => hits R = j+1+1).card:ℝ) ≤ A^(4*(j+1+1+1)) := by
      unfold A
      exact_mod_cast e
    refine (mul_le_mul_of_nonneg_right r (by positivity)).trans_eq ?_
    unfold x
    rw [show 4*(j+1+1+1) = 12+4*j by omega,pow_add,pow_mul,
      show j+1+1 = 2+j by omega,pow_add,div_pow]
    ring
  have total := sum_le_sum (s := range m) fun j _ => term j
  rw [← mul_sum] at total
  have t := total.trans (mul_le_mul_of_nonneg_left
    (geometric (show 0 ≤ x by unfold x; positivity) small m) (by positivity))
  rw [← sum_fiberwise_of_maps_to' hmap (fun j => 1/(n:ℝ)^j),sum_range_succ',sum_range_succ']
  simp only [sum_const,nsmul_eq_mul,zero,card_empty,Nat.cast_zero,zero_mul,add_zero,
    Nat.zero_add,pow_one]
  refine (add_le_add t one).trans_eq ?_
  unfold A
  ring

end Six.OrbitRunsPrice
