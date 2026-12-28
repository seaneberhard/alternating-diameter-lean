import Six.RouteLeaf

/-!
# Flattening a retained transition matrix

Paper.tex lines 1889–1893 and 2382–2391. We estimate the squared row
norms directly. Subtracting a constant from every coordinate costs at
most the inverse dimension when the outgoing mass is at most one.
The same argument on the transpose controls the columns.
-/

noncomputable section
namespace Six.RouteHS
open Real Finset Diameter250

variable {X : Type*} [Fintype X] {N δ : ℝ}

/-- The best constant approximation is the average of the outgoing row.
Any other constant gives an upper bound for its variance. -/
private theorem variance (hc : (Fintype.card X : ℝ) = N)
    (u : X → ℝ) (h0 : 0 ≤ ∑ y, u y) (hu : ∑ y, u y ≤ 1) (c : ℝ) :
    N * (∑ y, u y ^ 2) ≤ 1 + N * (∑ y, (u y - c) ^ 2) := by
  have e : ∑ y, (u y - c) ^ 2 =
      (∑ y, u y ^ 2) - 2 * (∑ y, u y) * c + N * c ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul, hc]
  rw [e]
  have h := pow_le_pow_left₀ h0 hu 2
  nlinarith only [h, sq_nonneg ((∑ y, u y) - N * c)]

/-- One step multiplies the squared error contribution by the squared
Hilbert–Schmidt distance from the uniform kernel. -/
theorem step (hc : (Fintype.card X : ℝ) = N) (hp : 0 < N)
    (K : Matrix X X ℝ) (hnn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y ≤ 1)
    (hs : ∑ x, ∑ y, (K x y - 1/N)^2 ≤ δ)
    (v : X → ℝ) (hv : ∀ i, 0 ≤ v i) (hm : ∑ i, v i ≤ 1) :
    (∑ y, ∑ i, v i * K i y) ≤ 1 ∧
    N * (∑ y, (∑ i, v i * K i y)^2) ≤ 1 + δ * (N * (∑ i, v i^2)) := by
  have hu : (∑ y, ∑ i, v i * K i y) ≤ 1 := by
    rw [sum_comm]
    refine le_trans ?_ hm
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_of_le_one_right (hv i) (hr i)
  refine ⟨hu, ?_⟩
  have h0 : 0 ≤ ∑ y, ∑ i, v i * K i y :=
    sum_nonneg fun y _ => sum_nonneg fun i _ => mul_nonneg (hv i) (hnn i y)
  let c := ∑ i, v i * (1 / N)
  refine (variance hc (fun y => ∑ i, v i * K i y) h0 hu c).trans ?_
  rw [mul_left_comm δ N, mul_comm δ]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hp.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sum_nonneg fun i _ => sq_nonneg (v i)))
  rw [sum_comm (f := fun i y => (K i y - 1/N)^2), mul_sum]
  apply sum_le_sum
  intro y _
  unfold c
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact sum_mul_sq_le_sq_mul_sq _ v (fun i => K i y - 1 / N)

variable [DecidableEq X]

/-- After m steps, the normalized row norm has a geometrically decaying
term plus a fixed value uniform in m. -/
theorem row_estimate (hc : (Fintype.card X : ℝ) = N) (hp : 0 < N)
    (K : Matrix X X ℝ) (hnn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y ≤ 1)
    (hs : ∑ x, ∑ y, (K x y - 1/N)^2 ≤ δ)
    (hd : 0 ≤ δ) (hδ : δ ≤ 0.000001) (m : ℕ) (x : X) :
    N * (∑ y, ((K ^ m) x y)^2) ≤ 1.00001 + δ^m * N := by
  suffices (∀ y, 0 ≤ (K ^ m) x y) ∧ (∑ y, (K ^ m) x y) ≤ 1 ∧
      N * (∑ y, ((K ^ m) x y)^2) ≤ 1.00001 + δ^m * N from this.2.2
  induction m with
  | zero =>
    simp [Matrix.one_apply]
    constructor
    · intro y
      split <;> norm_num
    · norm_num
  | succ m ih =>
    obtain ⟨hn,hm,hi⟩ := ih
    obtain ⟨h1,h2⟩ := step hc hp K hnn hr hs ((K ^ m) x) hn hm
    simp only [pow_succ K, Matrix.mul_apply]
    refine ⟨fun y => sum_nonneg fun i _ => mul_nonneg (hn i) (hnn i y), h1, h2.trans ?_⟩
    rw [pow_succ δ]
    linarith only [hδ, mul_le_mul_of_nonneg_left hi hd]

private theorem small_error {n : ℕ} (hn : Room n) :
    (n:ℝ)^(-0.016:ℝ) ≤ 0.000001 := by
  have hh : 1000000 ≤ (n:ℝ)^(0.016:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos hn.pos _), log_rpow hn.pos]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000), hn.long]
  rw [Real.rpow_neg hn.pos.le]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 1000000) hh).trans (by norm_num)

theorem bound {n : ℕ} (hn : Diameter250.Room n)
    (hc : (Fintype.card X : ℝ) = N) (hp : 0 < N) (hu : N ≤ (n:ℝ)^2)
    (K : Matrix X X ℝ) (hnn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑ y, K x y ≤ 1)
    (hcol : ∀ y, ∑ x, K x y ≤ 1)
    (hs : ∑ x, ∑ y, (K x y - 1/N)^2 ≤ (n:ℝ)^(-0.016:ℝ)) (x y : X) :
    (K ^ 400) x y ≤ 1.0001 / N := by
  have hd := (Real.rpow_pos_of_pos hn.pos (-0.016 : ℝ)).le
  have hδ := small_error hn
  have decay : ((n:ℝ)^(-0.016:ℝ))^200 * N ≤ 0.000001 := by
    refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hd 200)).trans ?_
    rw [← Real.rpow_mul_natCast hn.pos.le, ← Real.rpow_two (n:ℝ), ← Real.rpow_add hn.pos]
    exact (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans hδ
  have hrow := row_estimate hc hp K hnn hr hs hd hδ 200 x
  have hs' : ∑ i, ∑ j, (K.transpose i j - 1/N)^2 ≤ (n:ℝ)^(-0.016:ℝ) := by
    rw [sum_comm]
    exact hs
  have hcolumn := row_estimate hc hp K.transpose (fun i j => hnn j i) hcol hs' hd hδ 200 y
  rw [← Matrix.transpose_pow] at hcolumn
  simp only [Matrix.transpose_apply] at hcolumn
  have cross : 2 * (∑ i, (K ^ 200) x i * (K ^ 200) i y) ≤
      (∑ i, ((K ^ 200) x i)^2) + ∑ i, ((K ^ 200) i y)^2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      linarith only [sq_nonneg ((K ^ 200) x i - (K ^ 200) i y)]
  rw [show (400 : ℕ) = 200 + 200 from rfl, pow_add, Matrix.mul_apply, le_div_iff₀ hp]
  linarith only [hrow, hcolumn, decay, mul_le_mul_of_nonneg_left cross hp.le]

end Six.RouteHS
