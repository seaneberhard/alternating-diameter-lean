import Six.TraceThreshold
import Six.TraceBasis
import Six.TraceDisplacement
import Six.TraceJensen
import Six.TraceLog

/-!
# A single vector testing every positive walk

The argument in paper.tex, lines 2088–2104, works on any real finite-dimensional
orthogonal representation. In the application E is the complement of the constants
in the regular representation. No joint diagonalisation of two walks is needed.
-/

noncomputable section

namespace Six.TraceCommon

open TraceBasis TraceLog TraceDisplacement

variable {G E : Type*} [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k n N M : ℕ}

/-- Average of the isometries with the weights of a finite walk. -/
def walk (ρ : G → E →ₗᵢ[ℝ] E) (p : G → ℝ) : E →ₗ[ℝ] E :=
  ∑ g, p g • (ρ g).toLinearMap

theorem walk_apply (ρ : G → E →ₗᵢ[ℝ] E) (p : G → ℝ) (v : E) :
    walk ρ p v = ∑ g, p g • ρ g v := by
  simp [walk, LinearMap.sum_apply]

/-- Mean squared displacement of the vector in k copies of the representation. -/
def energy (ρ : G → E →ₗᵢ[ℝ] E) (p : G → ℝ) (z : Fin k → E) : ℝ :=
  ∑ g, p g * ∑ i, ‖ρ g (z i) - z i‖ ^ 2

/-- A prefix of any orthonormal basis tests a second, possibly noncommuting walk. -/
theorem moment_bound [FiniteDimensional ℝ E] (V : OrthonormalBasis (Fin n) ℝ E)
    (h : k ≤ n) (hk : 0 < k) (T : E →ₗ[ℝ] E) (hT : T.IsPositive)
    (htrace : LinearMap.trace ℝ E (T ^ M) ≤ 1 / 2) :
    ((∑ i : Fin k, inner ℝ (V (Fin.castLE h i)) (T (V (Fin.castLE h i)))) / (k : ℝ)) ^ M
      ≤ 1 / (2 * (k : ℝ)) := by
  have hn : Module.finrank ℝ E = n := by
    simpa using Module.finrank_eq_card_basis V.toBasis
  obtain ⟨W, y, _, hy, he, ht⟩ := spectral_data T hT hn
  rw [ht M] at htrace
  have hm := TraceJensen.mean_pow_le y (weight V W h) hk hy (weight_nonneg V W h)
    (row_sum V W h) (col_le V W h) htrace
  simpa only [diagonal V W h T y he] using hm

private theorem average_bound {a : Fin k → ℝ} {b : ℝ} (hk : 0 < k)
    (ha : ∀ i, 2 * (1 - a i) ≤ b) :
    2 * (1 - (∑ i, a i) / (k : ℝ)) ≤ b := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hkp : (0 : ℝ) < k := by positivity
  field_simp
  linarith

/-- The same vector works for every subsequent test. The first estimate is
(onetrace), the second gives an explicit constant when the power controls the
logarithm of the dimension. Normalization of the weights suffices throughout. -/
theorem common_vector_projected [FiniteDimensional ℝ E] (ρ : G → E →ₗᵢ[ℝ] E)
    (B : E →ₗ[ℝ] E) (p : G → ℝ) (hp : ∑ g, p g = 1) (hW : (walk ρ p - B).IsPositive)
    (hB : B * (walk ρ p - B) = 0)
    (hN : 0 < N) (hlarge : 1 / 2 < LinearMap.trace ℝ E ((walk ρ p - B) ^ N)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank ℝ E ∧ ∃ z : Fin k → E,
      energy ρ p z ≤ 1 ∧
      (∀ q : G → ℝ, (∑ g, q g) = 1 → walk ρ q = B → scale k N * energy ρ q z = 2) ∧
      ∀ (q : G → ℝ) (M : ℕ) (s : ℝ), (∑ g, q g) = 1 → (walk ρ q - B).IsPositive →
        0 < M → LinearMap.trace ℝ E ((walk ρ q - B) ^ M) ≤ 1 / 2 → energy ρ q z ≤ s ^ 2 →
        2 * (1 - (2 * (k : ℝ)) ^ (-(1 : ℝ) / M)) ≤ scale k N * s ^ 2 ∧
        (N : ℝ) ≤ 2 * s ^ 2 * (M + Real.log (2 * (k : ℝ))) ∧
        (Real.log (2 * (k : ℝ)) ≤ 2 * M → (N : ℝ) ≤ 6 * s ^ 2 * M) := by
  obtain ⟨V, v, hdec, hv, he, ht⟩ := spectral_data _ hW rfl
  rw [ht N] at hlarge
  obtain ⟨k, hk, h, hcut⟩ := TraceThreshold.select_prefix v hv hdec hlarge
  let U : Fin k → E := fun i => V (Fin.castLE h i)
  have hU (i : Fin k) : ‖U i‖ = 1 := V.norm_eq_one _
  have hU0 (i : Fin k) : B (U i) = 0 := by
    let j := Fin.castLE h i
    have hpos : v j ≠ 0 := by
      intro hz
      have ht' := hcut j i.isLt
      rw [hz, zero_pow hN.ne'] at ht'
      exact (show 0 < 1 / (4 * (k : ℝ)^2) by positivity).not_ge ht'
    have hzero : B ((walk ρ p - B) (V j)) = 0 := by
      change (B * (walk ρ p - B)) (V j) = 0
      rw [hB, LinearMap.zero_apply]
    rw [he, map_smul] at hzero
    exact (smul_eq_zero.mp hzero).resolve_left hpos
  have hb := scale_pos hk hN
  let z := scaled (scale k N) U
  have hd (q : G → ℝ) (hq : ∑ g, q g = 1) :
      scale k N * energy ρ q z =
        2 * (1 - (∑ i, inner ℝ (U i) ((walk ρ q - B) (U i))) / (k : ℝ)) :=
    by simpa only [LinearMap.sub_apply, hU0, sub_zero, energy, z] using
      displacement ρ q _ U hk hb hq (walk_apply ρ q) hU
  refine ⟨k, hk, h, z, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hb
    rw [hd _ hp, mul_one]
    apply average_bound hk
    intro i
    dsimp only [U]
    rw [he, real_inner_smul_right, V.inner_eq_one, mul_one]
    exact initial hk hN (hv _) (hcut _ i.isLt)
  · intro q hq hqB
    rw [hd _ hq, hqB]
    simp
  · intro q M s hq hY hM htrace hs
    have hm := root_bound hk hM (moment_bound V h hk _ hY htrace)
    have ht' : 2 * (1 - (2 * (k : ℝ)) ^ (-(1 : ℝ) / M)) ≤ scale k N * s ^ 2 := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hs hb.le)
      rw [hd q hq]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hm 1) (by norm_num)
    exact ⟨ht', power_bound hk hN hM ht', power_bound_six hk hN hM ht'⟩

/-- The same vector works for every subsequent test. The first estimate is
(onetrace), the second gives an explicit constant when the power controls the
logarithm of the dimension. Normalization of the weights suffices throughout. -/
theorem common_vector [FiniteDimensional ℝ E] (ρ : G → E →ₗᵢ[ℝ] E)
    (p : G → ℝ) (hp : ∑ g, p g = 1) (hW : (walk ρ p).IsPositive)
    (hN : 0 < N) (hlarge : 1 / 2 < LinearMap.trace ℝ E (walk ρ p ^ N)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Module.finrank ℝ E ∧ ∃ z : Fin k → E,
      energy ρ p z ≤ 1 ∧
      ∀ (q : G → ℝ) (M : ℕ) (s : ℝ), (∑ g, q g) = 1 → (walk ρ q).IsPositive →
        0 < M → LinearMap.trace ℝ E (walk ρ q ^ M) ≤ 1 / 2 → energy ρ q z ≤ s ^ 2 →
        2 * (1 - (2 * (k : ℝ)) ^ (-(1 : ℝ) / M)) ≤ scale k N * s ^ 2 ∧
        (N : ℝ) ≤ 2 * s ^ 2 * (M + Real.log (2 * (k : ℝ))) ∧
        (Real.log (2 * (k : ℝ)) ≤ 2 * M → (N : ℝ) ≤ 6 * s ^ 2 * M) := by
  obtain ⟨k, hk, hd, z, hz, _, ht⟩ := common_vector_projected ρ 0 p hp
    (by simpa using hW) (by simp) hN (by simpa using hlarge)
  exact ⟨k, hk, hd, z, hz, by simpa only [sub_zero] using ht⟩

end Six.TraceCommon
