import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The change of eigenbasis in the common vector test

The test in lines 2088–2104 of paper.tex uses a fixed initial segment of one
orthonormal basis to measure every subsequent walk. Here E is the orthogonal
complement of the constants. Only the second basis needs to diagonalise T.
-/

namespace Six.TraceBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n k : ℕ}
variable (V W : OrthonormalBasis (Fin n) ℝ E) (h : k ≤ n)

/-- Spectral weights of the first k test vectors in the eigenbasis W. -/
noncomputable def weight (i : Fin k) (j : Fin n) : ℝ :=
  (inner ℝ (V (Fin.castLE h i)) (W j)) ^ 2

theorem weight_nonneg (i : Fin k) (j : Fin n) : 0 ≤ weight V W h i j :=
  sq_nonneg _

theorem row_sum (i : Fin k) : ∑ j, weight V W h i j = 1 := by
  unfold weight
  rw [W.sum_sq_inner_left, V.norm_eq_one, one_pow]

theorem col_le (j : Fin n) : ∑ i, weight V W h i j ≤ 1 := by
  calc
    ∑ i, weight V W h i j ≤ ∑ i : Fin n, (inner ℝ (V i) (W j)) ^ 2 :=
      Finset.sum_le_sum_of_injOn (Fin.castLE h) (Fin.castLE_injective h).injOn
        (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    _ = 1 := by rw [V.sum_sq_inner_right, W.norm_eq_one, one_pow]

variable (T : E →ₗ[ℝ] E) (y : Fin n → ℝ) (hy : ∀ j, T (W j) = y j • W j)

include hy in
theorem diagonal (i : Fin k) :
    ∑ j, weight V W h i j * y j =
      inner ℝ (V (Fin.castLE h i)) (T (V (Fin.castLE h i))) := by
  let x := V (Fin.castLE h i)
  calc
    ∑ j, weight V W h i j * y j =
        inner ℝ x (T (∑ j, inner ℝ (W j) x • W j)) := by
      rw [map_sum, inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (inner ℝ x (W j)) ^ 2 * y j = _
      rw [map_smul, hy, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm x (W j), pow_two, mul_assoc, mul_comm (inner ℝ x (W j)) (y j)]
    _ = _ := by rw [W.sum_repr']

include hy in
theorem eigen_pow (m : ℕ) (j : Fin n) : (T ^ m) (W j) = y j ^ m • W j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ]
    change T ((T ^ m) (W j)) = _
    rw [ih, map_smul, hy, smul_smul]

include hy in
theorem diagonal_pow (m : ℕ) (i : Fin k) :
    ∑ j, weight V W h i j * y j ^ m =
      inner ℝ (V (Fin.castLE h i)) ((T ^ m) (V (Fin.castLE h i))) :=
  diagonal V W h (T ^ m) (fun j => y j ^ m) (eigen_pow W T y hy m) i

include hy in
theorem trace_pow (m : ℕ) : LinearMap.trace ℝ E (T ^ m) = ∑ j, y j ^ m := by
  rw [LinearMap.trace_eq_sum_inner _ W]
  apply Finset.sum_congr rfl
  intro j _
  rw [eigen_pow W T y hy, real_inner_smul_right, W.inner_eq_one, mul_one]

/-- The finite-dimensional spectral theorem supplies the data for the trace test
for every positive semidefinite walk, in decreasing order with multiplicities. -/
theorem spectral_data [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (hA : A.IsPositive)
    (hn : Module.finrank ℝ E = n) :
    ∃ B : OrthonormalBasis (Fin n) ℝ E, ∃ a : Fin n → ℝ,
      Antitone a ∧ (∀ j, 0 ≤ a j) ∧ (∀ j, A (B j) = a j • B j) ∧
      (∀ m : ℕ, LinearMap.trace ℝ E (A ^ m) = ∑ j, a j ^ m) := by
  have he : ∀ j, A (hA.isSymmetric.eigenvectorBasis hn j) =
      hA.isSymmetric.eigenvalues hn j • hA.isSymmetric.eigenvectorBasis hn j := by
    intro j
    simp
  exact ⟨_, _, hA.isSymmetric.eigenvalues_antitone hn, hA.nonneg_eigenvalues hn, he,
    trace_pow _ A _ he⟩

end Six.TraceBasis
