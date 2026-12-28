import Six.NestSym

/-!
# Mean cost of the symmetric circuit exception

Paper lines 933–937. The contribution of at most 2Q² diagrams for each
exceptional pair is averaged over the two independent sign strings.
-/

noncomputable section
namespace Six.NestBudget
open Classical Finset NestKernel NestSym

theorem price (i m Q : ℕ) (hQ : 2*m*2^i ≤ Q) (L : ℝ) (hL : 0 ≤ L) :
    distinctCost (fun a b : Signs m => 1 + 2*L + (if Bad i a b then 2*(Q:ℝ)^2 else 0)) ≤
      1 + 2*L + 64*(m+1:ℝ)^2 * Q^3 / (2:ℝ)^m := by
  let P := Signs m × Signs m
  let c := (1/(2:ℝ)^m) * (1/2^m) * (2 * (Q:ℝ)^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have base :
      (∑ a : Signs m, ∑ b : Signs m, weight a * weight b * (1+2*L)) = 1 + 2*L := by
    simp_rw [← sum_mul, ← mul_sum, weight_total m, mul_one]
    rw [weight_total m,one_mul]
  have extra :
      (∑ w : P, if Bad i w.1 w.2 then c else 0) ≤ 64*(m+1:ℝ)^2 * Q^3 / (2:ℝ)^m := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h : ((univ.filter fun w : P => Bad i w.1 w.2).card : ℝ) ≤
        (m+1:ℝ)^2 * Q * (2:ℝ)^(m+5) := by
      exact_mod_cast exceptional i m Q hQ
    refine (mul_le_mul_of_nonneg_right h hc).trans_eq ?_
    unfold c
    rw [pow_add]
    field_simp
    ring
  unfold P at extra
  rw [Fintype.sum_prod_type] at extra
  refine le_trans ?_ (add_le_add base.le extra)
  unfold distinctCost
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  by_cases eq : a = b
  · rw [ite_eq_left eq]
    exact add_nonneg (mul_nonneg (mul_nonneg (weight_nonneg a) (weight_nonneg b))
      (by positivity)) (by split <;> first | exact hc | exact le_rfl)
  · rw [ite_eq_right eq, mul_add]
    by_cases bad : Bad i a b <;> simp [bad,c,weight]

#print axioms price
end Six.NestBudget
