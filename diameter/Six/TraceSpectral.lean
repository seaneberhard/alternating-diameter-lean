import Six.TraceDiameter
import Six.TraceChebyshev
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! From scalar Chebyshev approximation to the large-trace alternative
in paper.tex lines 2078–2088. -/

namespace Six.TraceSpectral

open scoped Matrix.Norms.L2Operator
open Six.TraceDiameter Six.TraceChebyshev

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}

/-- Gershgorin places the real spectrum of a stochastic matrix in the unit interval
centered at zero. -/
theorem spectrum_interval (hW : ∀ i j, 0 ≤ W i j) (hr : ∀ i, ∑ j, W i j = 1)
    {x : ℝ} (hx : x ∈ spectrum ℝ W) : x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hx
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hx
  simp only [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs,
    fun j => abs_of_nonneg (hW i j), Finset.sum_erase_eq_sub (Finset.mem_univ i), hr] at hi
  obtain ⟨h₁, h₂⟩ := abs_le.mp hi
  constructor <;> linarith [hW i i]

/-- The Euclidean operator norm controls each matrix entry. -/
theorem entry_l2 (A : Matrix ι ι ℝ) (i j : ι) : |A i j| ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ ι := PiLp.single 2 j 1
  have h := (PiLp.norm_apply_le _ i).trans (A.l2_opNorm_mulVec e)
  simpa [e, PiLp.ofLp_single, Matrix.mulVec_single_one] using h

/-- Transfer a scalar polynomial error estimate to every entry, with no loss
depending on the dimension. -/
theorem power_approximation (hA : W.IsHermitian) (hW : ∀ i j, 0 ≤ W i j)
    (hr : ∀ i, ∑ j, W i j = 1) (p : Polynomial ℝ) (N : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x - x ^ N| ≤ ε)
    (i j : ι) : |(Polynomial.aeval W p) i j - (W ^ N) i j| ≤ ε := by
  let q := p - Polynomial.X ^ N
  have hs : IsSelfAdjoint W := Matrix.isHermitian_iff_isSelfAdjoint.mp hA
  have hn : ‖cfc q.eval W‖ ≤ ε := by
    apply norm_cfc_le hε
    intro x hx
    simpa [q] using hp x (spectrum_interval hW hr hx)
  rw [cfc_polynomial q W hs] at hn
  simp only [q, map_sub, map_pow, Polynomial.aeval_X] at hn
  exact (entry_l2 _ i j).trans hn

/-- If the walk has a pair beyond the Chebyshev cutoff times its step radius,
the trace of the power off the constants must exceed one half. The constant
diagonal hypothesis holds for every power of a regular walk. -/
theorem trace_of_far_pair {n N : ℕ} (hn : 2 ≤ n) (hN : 0 < N)
    (hcard : (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ n)
    (hA : W.PosSemidef) (hW : ∀ i j, 0 ≤ W i j)
    (hr : ∀ i, ∑ j, W i j = 1) (hc : ∀ i j, (W ^ N) i i = (W ^ N) j j)
    {d : ι → ι → ℝ} {R : ℝ} (hd : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hstep : ∀ i j, W i j ≠ 0 → d i j ≤ R) (hR : 0 ≤ R)
    (hfar : ∃ i j, (cutoff N ((n : ℝ) * Real.log n) : ℝ) * R < d i j) :
    1 / 2 < (center (W ^ N)).trace := by
  have hcol : ∀ j, ∑ i, W i j = 1 := by
    intro j
    have hs : ∀ i, W i j = W j i :=
      fun i => by simpa only [star_trivial] using hA.isHermitian.apply j i
    simp_rw [hs]
    exact hr j
  have hpos : (center (W ^ N)).PosSemidef := by
    rw [center_pow hr hcol hN]
    exact (center_posSemidef hA hr hcol).pow N
  let B := (n : ℝ) * Real.log n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hn')
  obtain ⟨i, j, hij⟩ := hfar
  let : Nonempty ι := ⟨i⟩
  have he := cutoff_error_lt (by positivity) (card_lt hn hcard)
  refine large_trace_of_far_pair hd ht hstep hR N hpos hc (approx N (cutoff N B)) ?_ ?_
  · intro a b
    exact (power_approximation hA.isHermitian hW hr _ N (by positivity : 0 ≤
      2 * Real.exp (-(9 * B / 2))) (cutoff_error hN hB) a b).trans_lt he
  · refine ⟨i, j, lt_of_le_of_lt ?_ hij⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (approx_natDegree_le ..)) hR

end Six.TraceSpectral
