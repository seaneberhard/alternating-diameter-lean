import Six.TraceRegular
import Six.TraceSpectral

/-!
# The common vector in the regular representation

Paper.tex lines 2078–2104 and 3228. The trace on the complement of the
constants is the ordinary trace after subtracting the averaging projection.
Its value is the group order times the return probability, minus one.
-/

noncomputable section

namespace Six.TraceTest

open TraceCommon TraceDiameter TraceRegular TraceLog TraceChebyshev

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n N M : ℕ}

def uniform (G : Type*) [Fintype G] (_ : G) : ℝ := 1 / (Fintype.card G : ℝ)

omit [DecidableEq G] in
theorem mass_uniform : ∑ g, uniform G g = 1 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp [uniform, h]

theorem centered (p : G → ℝ) :
    walk ρ p - walk ρ (uniform G) = Matrix.toEuclideanLin (center (K p)) := by
  rw [walk_eq, walk_eq, ← map_sub]
  rfl

theorem orthogonal (p : G → ℝ) (hp : ∑ g, p g = 1) :
    walk ρ (uniform G) * (walk ρ p - walk ρ (uniform G)) = 0 := by
  have h : K (uniform G) * center (K p) = 0 := by
    ext i j
    have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [K_apply (uniform G), uniform, center, Matrix.of_apply, ← Finset.mul_sum,
      Finset.sum_sub_distrib, column_sum, hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  let b := (EuclideanSpace.basisFun G ℝ).toBasis
  rw [centered, walk_eq, Matrix.toEuclideanLin_eq_toLin_orthonormal, Module.End.mul_eq_comp,
    ← Matrix.toLin_mul b b b, h, map_zero]

theorem centered_positive (p : G → ℝ) (hp : ∑ g, p g = 1) (hW : (K p).PosSemidef) :
    (walk ρ p - walk ρ (uniform G)).IsPositive := by
  rw [centered, Matrix.isPositive_toEuclideanLin_iff]
  exact center_posSemidef hW (fun i => (row_sum p i).trans hp)
    (fun j => (column_sum p j).trans hp)

theorem centered_trace (p : G → ℝ) (hp : ∑ g, p g = 1) (hN : 0 < N) :
    LinearMap.trace ℝ (EuclideanSpace ℝ G) ((walk ρ p - walk ρ (uniform G)) ^ N) =
      (center (K p ^ N)).trace := by
  rw [centered, Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_pow,
    Matrix.trace_toLin_eq, center_pow (fun i => (row_sum p i).trans hp)
      (fun j => (column_sum p j).trans hp) hN]

theorem trace_return (p : G → ℝ) (N : ℕ) :
    (center (K p ^ N)).trace =
      (Fintype.card G : ℝ) * (K p ^ N) 1 1 - 1 := by
  have hd (i : G) : center (K p ^ N) i i =
      (K p ^ N) 1 1 - 1 / (Fintype.card G : ℝ) := by
    change (K p ^ N) i i - _ = _
    rw [diagonal p N i 1]
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [Matrix.trace, Matrix.diag_apply, hd, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

set_option maxHeartbeats 150000 in
/-- The uniform energy identity also supplies the movement test of the paper.
Every other walk here is tested on the very same vector z. -/
theorem regular_test (p : G → ℝ) (hp : ∑ g, p g = 1) (hW : (K p).PosSemidef)
    (hN : 0 < N) (hlarge : 1 / 2 < (center (K p ^ N)).trace) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card G ∧ ∃ z : Fin k → EuclideanSpace ℝ G,
      energy ρ p z ≤ 1 ∧ scale k N * energy ρ (uniform G) z = 2 ∧
      ∀ (q : G → ℝ) (M : ℕ) (s : ℝ), (∑ g, q g) = 1 → (K q).PosSemidef →
        0 < M → (Fintype.card G : ℝ) * (K q ^ M) 1 1 ≤ 3 / 2 →
        energy ρ q z ≤ s ^ 2 → Real.log (2 * (Fintype.card G : ℝ)) ≤ 2 * M →
        (N : ℝ) ≤ 6 * s ^ 2 * M := by
  rw [← centered_trace p hp hN] at hlarge
  obtain ⟨k, hk, hd, z, hz, hu, ht⟩ := common_vector_projected (G := G) (E := EuclideanSpace ℝ G) ρ (walk ρ (uniform G)) p hp
    (centered_positive p hp hW) (orthogonal p hp) hN hlarge
  have hk' : k ≤ Fintype.card G := by simpa only [finrank_euclideanSpace] using hd
  refine ⟨k, hk, hk', z, hz, hu (uniform G) mass_uniform rfl, ?_⟩
  intro q M s hq hY hM hret hs hsize
  have hsmall : LinearMap.trace ℝ (EuclideanSpace ℝ G)
      ((walk ρ q - walk ρ (uniform G)) ^ M) ≤ 1 / 2 := by
    rw [centered_trace q hq hM, trace_return]
    linarith only [hret]
  apply (ht q M s hq (centered_positive q hq hY) hM hsmall hs).2.2
  apply le_trans _ hsize
  exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk') (by norm_num))

/-- A distant pair supplies the large trace hypothesis of the regular test. -/
theorem trace_of_far_pair (p : G → ℝ) (hp : ∑ g, p g = 1) (hW : (K p).PosSemidef)
    (hn : 2 ≤ n) (hN : 0 < N) (hcard : (Fintype.card G : ℝ) ≤ (n : ℝ) ^ n)
    (hpos : ∀ g, 0 ≤ p g)
    {d : G → G → ℝ} {R : ℝ} (hd : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i k ≤ d i j + d j k)
    (hstep : ∀ i j, p (i * j⁻¹) ≠ 0 → d i j ≤ R) (hR : 0 ≤ R)
    (hfar : ∃ i j, (cutoff N ((n : ℝ) * Real.log n) : ℝ) * R < d i j) :
    1 / 2 < (center (K p ^ N)).trace :=
  TraceSpectral.trace_of_far_pair hn hN hcard hW (fun i j => hpos (i * j⁻¹))
    (fun i => (row_sum p i).trans hp) (diagonal p N) hd ht hstep hR hfar

end Six.TraceTest
