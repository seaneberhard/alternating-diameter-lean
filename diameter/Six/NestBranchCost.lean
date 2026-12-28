import Six.NestCycles
import Six.NestBranch
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total charge for a fixed signed script

Paper.tex lines 929–935. A degree-two diagram is the principal one unless
the script has a symmetry. The positive excess diagrams have a summable
geometric bound, with at most forty-four recorded entries per unit of excess.
-/

noncomputable section
namespace Six.NestBranchCost
open Six.NestPattern Six.NestBranch Classical Finset

variable {q r : ℕ} [NeZero q]

private lemma geometric {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) (m : ℕ) :
    ∑ j ∈ range m, x^(j+1) ≤ 2*x := by
  have nn : 0 ≤ ∑ j ∈ range m, x^j := sum_nonneg fun j _ => pow_nonneg hx j
  have cap : ∑ j ∈ range m, x^j ≤ 2 := by
    linarith only [geom_sum_mul x m, pow_nonneg hx m, mul_le_mul_of_nonneg_right h nn]
  simp only [pow_succ, ← sum_mul]
  exact mul_le_mul_of_nonneg_right cap hx

private lemma cycles (s : Script q) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (T : Finset (Pattern r q)) (hc : ∀ P ∈ T, Cycle s P) :
    (T.card : ℝ) ≤ 1 + (if s.Bad then 2*(q:ℝ)^2 else 0) := by
  let f : ↥T → {P : Pattern r q // Cycle s P} := fun x => ⟨x.val,hc _ x.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun y : {P : Pattern r q // Cycle s P} => y.val) h)
  have e := (Nat.card_le_card_of_injective f inj).trans (NestCycles.card s hr hr')
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at e
  by_cases bad : s.Bad
  · rw [ite_eq_left bad, add_comm]
    rw [ite_eq_left bad] at e
    exact_mod_cast e
  · rw [ite_eq_right bad, add_zero]
    rw [ite_eq_right bad] at e
    exact_mod_cast e

theorem pay (s : Script q) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (T : Finset (Pattern r q)) (b : Pattern r q → ℕ)
    (hv : ∀ P ∈ T, ∃ H, Valid s (b P) P H)
    (hc : ∀ P ∈ T, b P = 0 → Cycle s P)
    (n : ℕ) (hn : 1 ≤ n) (h : (8*(q:ℝ))^44 / n ≤ 1/2) :
    (∑ P ∈ T, 1/(n:ℝ)^(b P)) ≤
      1 + 2*((8*(q:ℝ))^44 / n) + (if s.Bad then 2*(q:ℝ)^2 else 0) := by
  let x := (8*(q:ℝ))^44 / n
  let m := T.sup b
  have hmap : ∀ P ∈ T, b P ∈ range (m+1) :=
    fun _ hP => mem_range.mpr (Nat.lt_succ_of_le (le_sup hP))
  have zero := cycles s hr hr' (T.filter fun P => b P = 0)
    (fun P hP => hc P (mem_filter.mp hP).1 (mem_filter.mp hP).2)
  have branch (j : ℕ) :
      ((T.filter fun P => b P = j+1).card : ℝ) * (1/(n:ℝ)^(j+1)) ≤ x^(j+1) := by
    have bound := branch_count s hr' (show 0 < j+1 by omega) (T.filter fun P => b P = j+1)
      (fun P hP => by rw [← (mem_filter.mp hP).2]; exact hv P (mem_filter.mp hP).1)
    have real : ((T.filter fun P => b P = j+1).card : ℝ) ≤
        (8*(q:ℝ))^(44*(j+1)) := by exact_mod_cast bound
    refine (mul_le_mul_of_nonneg_right real (by positivity)).trans_eq ?_
    unfold x
    rw [div_pow, pow_mul, mul_one_div]
  rw [← sum_fiberwise_of_maps_to' hmap (fun j => 1/(n:ℝ)^j),sum_range_succ']
  simp only [sum_const, nsmul_eq_mul, pow_zero, div_one, mul_one]
  have total := (sum_le_sum (s := range m) fun j _ => branch j).trans
    (geometric (div_nonneg (by positivity) (Nat.cast_pos.mpr (show 0 < n from hn)).le) h m)
  linarith only [total,zero]

end Six.NestBranchCost
