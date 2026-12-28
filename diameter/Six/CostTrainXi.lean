import Six.CostTrainPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
The list-size coefficient in short-conjugates.tex, lines 1492–1498,
3101–3149. The certificate contains 21 entries with strides of 10,
followed by the terminal entry at offset 205. The coefficient 11 on
that last entry accounts for both terminal sums and the end term.
-/

namespace Six.CostTrainXi

/-- Here b is the reduced base, after subtracting 0.00001. -/
noncomputable def xi (N : ℕ) (b H G : ℝ) : ℝ :=
  0.000002 + ((∑ j ∈ Finset.range 21, CostTrainPower.term 4.86 (N+10*j) b H G / 2^j) +
    11 * CostTrainPower.term 4.86 (N+205) b H G / 2^20) / ((N:ℝ)+10)

/-- Clear the dyadic denominators in the first m terms. -/
private def weighted (es : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => weighted es j + es.getD j 0 * 2^(20-j)

private theorem cast_weighted (es : List ℕ) (m : ℕ) (hm : m ≤ 21) :
    (weighted es m : ℝ) / 2^20 =
      ∑ j ∈ Finset.range m, (es.getD j 0 : ℝ) / 2^j := by
  induction m with
  | zero => simp [weighted]
  | succ j ih =>
    rw [weighted, Nat.cast_add, add_div, ih (by omega), Finset.sum_range_succ]
    congr 1
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity),
      mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

/-- The last comparison is in units of 10⁻¹⁰ divided by 2²⁰(N+10). -/
def check (N b H G X : ℕ) (es : List ℕ) : Bool :=
  decide (es.length = 22) &&
  (List.range 21).all (fun j => CostTrainPower.check 486 (N+10*j) b H G (es.getD j 0)) &&
  CostTrainPower.check 486 (N+205) b H G (es.getD 21 0) &&
  decide (20000 * 2^20 * (N+10) + weighted es 21 + 11 * es.getD 21 0 ≤ X * 2^20 * (N+10))

private theorem finish {T U W E Z n : ℝ} (hn : 0 ≤ n)
    (ht : T ≤ W / 2^20 / 10000000000)
    (hu : U ≤ E / 10000000000)
    (hz : 20000 * 2^20 * (n+10) + W + 11 * E ≤ Z * 2^20 * (n+10)) :
    0.000002 + (T + 11 * U / 2^20) / (n+10) ≤ Z / 10000000000 := by
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith only [ht, hu, hz]

theorem sound {N b H G X : ℕ} {es : List ℕ} (h : check N b H G X es = true) :
    0 < xi N (b/100000) (H/10) (G/100) ∧
      xi N (b/100000) (H/10) (G/100) ≤ (X:ℝ)/10000000000 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨_, first⟩, last⟩, total⟩ := h
  let t (j : ℕ) := CostTrainPower.term 4.86 j (b/100000) (H/10) (G/100)
  have step {j E : ℕ} (hj : CostTrainPower.check 486 j b H G E = true) :
      0 < t j ∧ t j ≤ (E:ℝ)/10000000000 := by
    have hh := CostTrainPower.sound hj
    rw [show ((486:ℕ):ℝ) / 100 = 4.86 by norm_num] at hh
    exact hh
  have hlast := step last
  have hfirst (j : ℕ) (hj : j ∈ Finset.range 21) :=
    step (first j (Finset.mem_range.mp hj))
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range 21, t (N+10*j) / 2^j :=
    Finset.sum_nonneg fun j hj => div_nonneg (hfirst j hj).1.le (by positivity)
  have hsum : (∑ j ∈ Finset.range 21, t (N+10*j) / 2^j) ≤
      (weighted es 21 : ℝ) / 2^20 / 10000000000 := by
    rw [cast_weighted es 21 le_rfl, div_eq_mul_inv _ (10000000000:ℝ), Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← div_eq_mul_inv, div_right_comm (es.getD j 0 : ℝ)]
    exact div_le_div_of_nonneg_right (hfirst j hj).2 (by positivity)
  unfold xi
  constructor
  · exact add_pos_of_pos_of_nonneg (by norm_num)
      (div_nonneg (add_nonneg hnonneg
        (div_nonneg (mul_nonneg (by norm_num) hlast.1.le) (by positivity))) (by positivity))
  · refine finish (by positivity) hsum hlast.2 ?_
    exact_mod_cast total

end Six.CostTrainXi
