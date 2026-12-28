import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The small trace alternative in paper.tex lines 2078–2086. -/

namespace Six.TraceDiameter

variable {ι : Type*} [Fintype ι]

/-- Subtract the projection onto the constant functions. -/
noncomputable def center (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => P i j - 1 / (Fintype.card ι : ℝ)

/-- For a positive semidefinite matrix the quadratic form at `eᵢ + eⱼ`
gives the required lower bound without taking a square root. -/
theorem neg_diag_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hd : ∀ i j, A i i = A j j) (i j : ι) : -A i i ≤ A i j := by
  classical
  have h := hA.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hsym : A j i = A i j := by simpa only [star_trivial] using hA.isHermitian.apply i j
  simp only [star_trivial, add_dotProduct, Matrix.mulVec_add, dotProduct_add,
    single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply] at h
  linarith [hd i j]

/-- The centered trace controls each entry when the diagonal is constant. -/
theorem entry_lower_bound {P : Matrix ι ι ℝ} (hA : (center P).PosSemidef)
    (hd : ∀ i j, P i i = P j j) (ht : (center P).trace ≤ 1 / 2) (i j : ι) :
    1 / (2 * (Fintype.card ι : ℝ)) ≤ P i j := by
  have hc : ∀ i j, center P i i = center P j j :=
    fun i j => congrArg (fun x => x - 1 / (Fintype.card ι : ℝ)) (hd i j)
  have htrace : (center P).trace = (Fintype.card ι : ℝ) * center P i i := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, fun j => hc j i, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [htrace] at ht
  have hcard : 0 < (Fintype.card ι : ℝ) := by
    let : Nonempty ι := ⟨i⟩
    positivity
  have hdiag : center P i i ≤ 1 / (2 * (Fintype.card ι : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hentry := neg_diag_le hA hc i j
  have hoff : center P i j = P i j - 1 / (Fintype.card ι : ℝ) := rfl
  have hid : 1 / (Fintype.card ι : ℝ) = 2 * (1 / (2 * (Fintype.card ι : ℝ))) := by
    field_simp
  linarith

/-- A polynomial approximation with this entrywise error has full support. -/
theorem positive_approximation {P Q : Matrix ι ι ℝ} (hA : (center P).PosSemidef)
    (hd : ∀ i j, P i i = P j j) (ht : (center P).trace ≤ 1 / 2)
    (herr : ∀ i j, |Q i j - P i j| < 1 / (2 * (Fintype.card ι : ℝ))) (i j : ι) :
    0 < Q i j := by
  linarith [(abs_lt.mp (herr i j)).1, entry_lower_bound hA hd ht i j]

variable [DecidableEq ι] {W : Matrix ι ι ℝ} {R : ℝ} {d : ι → ι → ℝ}

/-- The support of a power is bounded by the number of steps times the radius. -/
theorem pow_radius (hd : ∀ i, d i i = 0) (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hW : ∀ i j, W i j ≠ 0 → d i j ≤ R) (m : ℕ) (i j : ι) (h : (W ^ m) i j ≠ 0) :
    d i j ≤ (m : ℝ) * R := by
  induction m generalizing i j with
  | zero =>
    have hij : i = j := by
      by_contra hij
      simp [hij] at h
    subst j
    simp [hd]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hk
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (ht i k j).trans (add_le_add (ih i k h1) (hW k j h2))

/-- Arbitrary real coefficients are allowed, as in the Chebyshev truncation. -/
theorem polynomial_radius (hd : ∀ i, d i i = 0) (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hW : ∀ i j, W i j ≠ 0 → d i j ≤ R) (hR : 0 ≤ R) (p : Polynomial ℝ) (i j : ι)
    (h : (Polynomial.aeval W p) i j ≠ 0) : d i j ≤ (p.natDegree : ℝ) * R := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply] at h
  obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.smul_apply, smul_eq_mul] at hne
  have hm' : m ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  exact (pow_radius hd ht hW m i j (mul_ne_zero_iff.mp hne).2).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm') hR)

/-- A pair past the radius of the approximation forces a large trace off constants. -/
theorem large_trace_of_far_pair (hd : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hW : ∀ i j, W i j ≠ 0 → d i j ≤ R) (hR : 0 ≤ R)
    (N : ℕ) (hA : (center (W ^ N)).PosSemidef)
    (hc : ∀ i j, (W ^ N) i i = (W ^ N) j j) (p : Polynomial ℝ)
    (herr : ∀ i j, |(Polynomial.aeval W p) i j - (W ^ N) i j| <
      1 / (2 * (Fintype.card ι : ℝ)))
    (hfar : ∃ i j, (p.natDegree : ℝ) * R < d i j) :
    1 / 2 < (center (W ^ N)).trace := by
  obtain ⟨i, j, hij⟩ := hfar
  by_contra! h
  exact hij.not_ge (polynomial_radius hd ht hW hR p i j
    (positive_approximation hA hc h herr i j).ne')

section Projection

open scoped Matrix

private noncomputable def proj (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  Matrix.of fun _ _ => 1 / (Fintype.card ι : ℝ)

omit [DecidableEq ι] in
private theorem mul_proj (hr : ∀ i, ∑ j, W i j = 1) : W * proj ι = proj ι := by
  ext i j
  simp only [Matrix.mul_apply, proj, Matrix.of_apply, ← Finset.sum_mul, hr, one_mul]

omit [DecidableEq ι] in
private theorem proj_mul (hc : ∀ j, ∑ i, W i j = 1) : proj ι * W = proj ι := by
  ext i j
  simp only [Matrix.mul_apply, proj, Matrix.of_apply, ← Finset.mul_sum, hc, mul_one]

omit [DecidableEq ι] in
private theorem proj_mul_proj : proj ι * proj ι = proj ι := by
  apply mul_proj
  intro i
  let : Nonempty ι := ⟨i⟩
  have h : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp [proj, h]

omit [DecidableEq ι] in
theorem center_posSemidef (hW : W.PosSemidef) (hr : ∀ i, ∑ j, W i j = 1)
    (hc : ∀ j, ∑ i, W i j = 1) : (center W).PosSemidef := by
  classical
  have hJ : (proj ι)ᴴ = proj ι := by ext; simp [proj]
  have h := hW.conjTranspose_mul_mul_same (1 - proj ι)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hJ, sub_mul, one_mul, proj_mul hc,
    mul_sub, mul_one, sub_mul, mul_proj hr, proj_mul_proj, sub_self, sub_zero] at h
  exact h

/-- Since the projection is fixed on the left and on the right, centering
commutes with all positive powers. -/
theorem center_pow (hr : ∀ i, ∑ j, W i j = 1) (hc : ∀ j, ∑ i, W i j = 1)
    {N : ℕ} (hN : 0 < N) : center (W ^ N) = center W ^ N := by
  have hp : ∀ m : ℕ, W ^ m * proj ι = proj ι := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_assoc, mul_proj hr, ih]
  change W ^ N - proj ι = (W - proj ι) ^ N
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [pow_succ, pow_succ, ← ih, mul_sub, sub_mul, proj_mul hc, sub_mul,
      hp, proj_mul_proj, sub_self, sub_zero]

end Projection
end Six.TraceDiameter
