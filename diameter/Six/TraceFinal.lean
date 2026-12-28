import Six.TraceTest
import Six.TraceCutoff
import Six.TraceQuotients

/-!
# The regular representation test at exponent 6.22

Paper.tex lines 2078–2104, with the parameters of line 3228. For a walk
of radius at most n^1.626 on a finite group, a pair farther apart than
n^6.22 gives a single test vector. Some group element displaces it by
more than n^3.59, and the same vector tests every subsequent positive walk.
-/

noncomputable section

namespace Six.TraceFinal

open TraceCommon TraceRegular TraceLog TraceTest Filter WithLp

variable {G : Type*} [Group G] [Fintype G] {n k : ℕ}

/-- The action on the Hilbert direct sum of k copies. -/
abbrev Space (G : Type*) (k : ℕ) := PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ G)

def copies (G : Type*) [Group G] [Fintype G] (k : ℕ) :
    G →* (Space G k →ₗᵢ[ℝ] Space G k) where
  toFun g := (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin k =>
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.mulLeft g))).toLinearIsometry
  map_one' := by
    ext v i j
    change v i ((1 : G)⁻¹ * j) = v i j
    simp
  map_mul' g h := by
    ext v i j
    change v i ((g * h)⁻¹ * j) = v i (h⁻¹ * (g⁻¹ * j))
    simp [mul_assoc]

def D (z : Fin k → EuclideanSpace ℝ G) (g : G) : ℝ :=
  ‖copies G k g (toLp 2 z) - toLp 2 z‖

theorem energy_eq (q : G → ℝ) (z : Fin k → EuclideanSpace ℝ G) :
    energy ρ q z = ∑ g, q g * D z g ^ 2 := by
  simp only [energy, D, PiLp.norm_sq_eq_of_L2]
  rfl

theorem D_mul (z : Fin k → EuclideanSpace ℝ G) (g h : G) :
    D z (g * h) ≤ D z g + D z h := by
  let A := copies G k
  let v : Space G k := toLp 2 z
  change ‖A (g * h) v - v‖ ≤ ‖A g v - v‖ + ‖A h v - v‖
  rw [map_mul, add_comm, ← (A g).norm_map (A h v - v), map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem D_inv (z : Fin k → EuclideanSpace ℝ G) (g : G) :
    D z g⁻¹ = D z g := by
  have h := TraceQuotients.quotient_norm (copies G k) (toLp 2 z) g 1
  rw [mul_one, map_one] at h
  exact h

/-- The size condition for the power comparison, also valid for k equal to
the group order. -/
theorem log_card (hn : 2 ≤ n) (hk : 0 < k) (hcard : (k : ℝ) ≤ (n : ℝ) ^ n) :
    Real.log (2 * (k : ℝ)) ≤ 2 * ((n : ℝ) * Real.log n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hnon := Real.log_nonneg (show (1 : ℝ) ≤ n by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hm := Real.log_le_log (by positivity : (0 : ℝ) < k) hcard
  rw [Real.log_pow] at hm
  linarith only [hm, hlog, mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) hnon]

private theorem movement_bound {N : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hcard : (k : ℝ) ≤ (n : ℝ) ^ n)
    (hl : Real.log n ≤ 1 / 72 * (n : ℝ) ^ (0.001 : ℝ))
    (hN : (n : ℝ) ^ (8.187 : ℝ) ≤ N) :
    scale k N * ((n : ℝ) ^ (3.59 : ℝ)) ^ 2 < 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by linarith
  have h0 : (0 : ℝ) < n := by linarith
  have hN' : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  rw [scale, div_mul_eq_mul_div, div_lt_iff₀ hN']
  calc
    _ ≤ 4 * (2 * ((n : ℝ) * (1 / 72 * (n : ℝ) ^ (0.001 : ℝ)))) *
        ((n : ℝ) ^ (3.59 : ℝ)) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (log_card hn hk hcard).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl h0.le) (by norm_num))
    _ = 1 / 9 * (n : ℝ) ^ (8.181 : ℝ) := by
      rw [show (8.181 : ℝ) = (0.001 + 1) + 3.59 * (2 : ℕ) by norm_num,
          Real.rpow_add h0, Real.rpow_add_one h0.ne', Real.rpow_mul_natCast h0.le]
      ring
    _ < 2 * (N : ℝ) := by
      have hle := (Real.rpow_le_rpow_of_exponent_le h1
        (by norm_num : (8.181 : ℝ) ≤ 8.187)).trans hN
      linarith only [hle, hN']

theorem large_displacement {N : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hcard : (k : ℝ) ≤ (n : ℝ) ^ n)
    (hl : Real.log n ≤ 1 / 72 * (n : ℝ) ^ (0.001 : ℝ))
    (hN : (n : ℝ) ^ (8.187 : ℝ) ≤ N)
    (z : Fin k → EuclideanSpace ℝ G) (hu : scale k N * energy ρ (uniform G) z = 2) :
    ∃ g : G, (n : ℝ) ^ (3.59 : ℝ) < D z g := by
  by_contra! h
  have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN' : 0 < N := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hN)
  have he : energy ρ (uniform G) z ≤ ((n : ℝ) ^ (3.59 : ℝ)) ^ 2 := by
    rw [energy_eq]
    calc
      _ ≤ ∑ g : G, uniform G g * ((n : ℝ) ^ (3.59 : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (show 0 ≤ D z g from norm_nonneg _) (h g) 2)
          (by unfold uniform; positivity)
      _ = _ := by rw [← Finset.sum_mul, mass_uniform, one_mul]
  have hlt := (mul_le_mul_of_nonneg_left he (scale_pos hk hN').le).trans_lt
    (movement_bound hn hk hcard hl hN)
  exact hlt.ne hu


private theorem eventually_log : ∀ᶠ n : ℕ in atTop,
    Real.log n ≤ 1 / 72 * (n : ℝ) ^ (0.001 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).bound
    (by norm_num : (0 : ℝ) < 1 / 72)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (0.001 : ℝ))] at hn
  exact (le_abs_self _).trans hn

/-- A single z detects every subsequent walk meeting the return bound. -/
theorem eventually_test : ∀ᶠ n : ℕ in atTop,
    ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G],
    (Fintype.card G : ℝ) ≤ (n : ℝ) ^ n →
    ∀ (p : G → ℝ), (∑ g, p g) = 1 → (K p).PosSemidef → (∀ g, 0 ≤ p g) →
    ∀ (d : G → G → ℝ), (∀ i, d i i = 0) → (∀ i j l, d i l ≤ d i j + d j l) →
    (∀ i j, p (i * j⁻¹) ≠ 0 → d i j ≤ (n : ℝ) ^ (1.626 : ℝ)) →
    (∃ i j, (n : ℝ) ^ (6.22 : ℝ) < d i j) →
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card G ∧ ∃ z : Fin k → EuclideanSpace ℝ G,
      energy ρ p z ≤ 1 ∧ (∃ g : G, (n : ℝ) ^ (3.59 : ℝ) < D z g) ∧
      ∀ (q : G → ℝ) (M : ℕ) (s : ℝ), (∑ g, q g) = 1 → (K q).PosSemidef →
        (n : ℝ) * Real.log n ≤ M → (Fintype.card G : ℝ) * (K q ^ M) 1 1 ≤ 3 / 2 →
        energy ρ q z ≤ s ^ 2 → (n : ℝ) ^ (8.187 : ℝ) ≤ 6 * s ^ 2 * M := by
  filter_upwards [eventually_ge_atTop 2, eventually_log] with n hn hl
  intro G _ _ _ hcard p hp hW hpos d hd ht hstep hfar
  let N := ⌈(n : ℝ) ^ (8.187 : ℝ)⌉₊
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < n := by linarith only [hn']
  have hN : (n : ℝ) ^ (8.187 : ℝ) ≤ N := Nat.le_ceil _
  have hN' : 0 < N := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hN)
  obtain ⟨i, j, hij⟩ := hfar
  have hlarge := trace_of_far_pair p hp hW hn hN' hcard hpos hd ht hstep (by positivity)
    ⟨i, j, (TraceCutoff.cutoff_lt hn' hl).trans hij⟩
  obtain ⟨k, hk, hk', z, hz, hu, htest⟩ := regular_test p hp hW hN' hlarge
  refine ⟨k, hk, hk', z, hz, large_displacement hn hk
    ((Nat.cast_le.mpr hk').trans hcard) hl hN z hu, ?_⟩
  intro q M s hq hY hM hret hs
  have hM' : 0 < M := Nat.cast_pos.mp (lt_of_lt_of_le
    (mul_pos hp' (Real.log_pos (by linarith only [hn']))) hM)
  exact hN.trans (htest q M s hq hY hM' hret hs ((log_card hn Fintype.card_pos hcard).trans
    (mul_le_mul_of_nonneg_left hM (by norm_num))))

end Six.TraceFinal
