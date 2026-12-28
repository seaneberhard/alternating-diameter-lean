import Six.TraceFinal
import Mathlib.Analysis.Matrix.PosDef

/-!
# The lazy walk and the displacement of powers

Paper.tex lines 1391–1407 and 3228. We use the interval of 2A+1 successive
powers starting at u^(-A), with repetitions counted. The energy estimate for
the full walk bounds the energy of the opening law and the displacement of
every power individually.
-/

noncomputable section

namespace Six.TraceLazy

open TraceFinal TraceRegular TraceCommon Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A k : ℕ}

/-- Every symmetric lazy probability on a finite group defines a positive walk. -/
theorem positive (p : G → ℝ) (hp : ∑ g, p g = 1) (hpos : ∀ g, 0 ≤ p g)
    (hsym : ∀ g, p g⁻¹ = p g) (hlazy : 1 / 2 ≤ p 1) : (K p).PosSemidef := by
  have ha : (K p).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, K_apply, K_apply]
    simpa using hsym (i * j⁻¹)
  apply ha.posSemidef_iff_eigenvalues_nonneg.mpr
  intro l
  change 0 ≤ ha.eigenvalues l
  have hx := ha.eigenvalues_mem_spectrum_real l
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hx
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hx
  have hn (j : G) : 0 ≤ K p i j := hpos (i * j⁻¹)
  simp only [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs,
    fun j => abs_of_nonneg (hn j), Finset.sum_erase_eq_sub (Finset.mem_univ i),
    row_sum p i, hp, K_apply p i i, mul_inv_cancel] at hi
  linarith only [(abs_le.mp hi).1, hlazy]

def power (u : G) (A i : ℕ) := u ^ i * (u ^ A)⁻¹

def powers (u : G) (A : ℕ) (g : G) : ℝ :=
  (∑ i ∈ range (2*A+1), if power u A i = g then (1 : ℝ) else 0) / (2*A+1 : ℝ)

def law (v : G → ℝ) (u : G) (A : ℕ) (g : G) : ℝ :=
  (if g = 1 then 1 / 2 else 0) + (v g + v g⁻¹) / 8 + powers u A g / 4

omit [Fintype G] in
theorem powers_nonneg (u : G) (A : ℕ) (g : G) : 0 ≤ powers u A g := by
  unfold powers
  positivity

theorem powers_mean (u : G) (A : ℕ) (f : G → ℝ) :
    ∑ g, powers u A g * f g =
      (∑ i ∈ range (2*A+1), f (power u A i)) / (2*A+1 : ℝ) := by
  simp only [powers, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp

theorem powers_mass (u : G) (A : ℕ) : ∑ g, powers u A g = 1 := by
  have h := powers_mean u A fun _ => 1
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] at h
  rw [h, div_self (by positivity)]

omit [Fintype G] [DecidableEq G] in
theorem power_rev (u : G) (A i : ℕ) (hi : i ≤ 2*A) :
    power u A (2*A-i) = (power u A i)⁻¹ := by
  unfold power
  rw [mul_inv_rev, inv_inv]
  apply mul_right_cancel (b := u^A)
  rw [inv_mul_cancel_right]
  apply mul_right_cancel (b := u^i)
  rw [← pow_add, Nat.sub_add_cancel hi, two_mul, pow_add]
  rw [mul_assoc, pow_mul_comm u A i, mul_assoc, inv_mul_cancel_left]

omit [Fintype G] in
theorem powers_inv (u : G) (A : ℕ) (g : G) : powers u A g⁻¹ = powers u A g := by
  unfold powers
  congr 1
  rw [← sum_range_reflect (fun i => if power u A i = g⁻¹ then (1 : ℝ) else 0)]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel, power_rev _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))]
  simp

theorem law_mass (v : G → ℝ) (hv : ∑ g, v g = 1) (u : G) (A : ℕ) :
    ∑ g, law v u A g = 1 := by
  have h : (∑ g, v g⁻¹) = ∑ g, v g := Equiv.sum_comp (Equiv.inv G) v
  simp only [law, sum_add_distrib, ← sum_div, h, hv, powers_mass]
  simp
  norm_num

omit [Fintype G] in
theorem law_nonneg (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) (u : G) (A : ℕ) (g : G) :
    0 ≤ law v u A g := by
  unfold law
  have := powers_nonneg u A g
  have h := hv g
  have hi := hv g⁻¹
  positivity

theorem law_positive (v : G → ℝ) (hv : ∑ g, v g = 1) (hpos : ∀ g, 0 ≤ v g)
    (u : G) (A : ℕ) : (K (law v u A)).PosSemidef := by
  apply positive _ (law_mass v hv u A) (law_nonneg v hpos u A)
  · intro g
    simp [law, powers_inv, add_comm (v g⁻¹)]
  · simp only [law, ite_true, inv_one]
    linarith only [hpos 1, powers_nonneg u A 1]

theorem component_energy (v : G → ℝ) (hpos : ∀ g, 0 ≤ v g) (u : G) (A : ℕ)
    (z : Fin k → EuclideanSpace ℝ G) (hz : energy ρ (law v u A) z ≤ 1) :
    energy ρ v z ≤ 4 ∧ energy ρ (powers u A) z ≤ 4 := by
  simp only [energy_eq] at hz ⊢
  have h : (∑ g, v g⁻¹ * D z g ^ 2) = ∑ g, v g * D z g ^ 2 := by
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    simp [D_inv]
  have hb : 0 ≤ ∑ g, (if g = (1 : G) then (1 : ℝ) / 2 else 0) * D z g ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have hv : 0 ≤ ∑ g, v g * D z g ^ 2 :=
    sum_nonneg fun g _ => mul_nonneg (hpos g) (sq_nonneg _)
  have hp : 0 ≤ ∑ g, powers u A g * D z g ^ 2 :=
    sum_nonneg fun g _ => mul_nonneg (powers_nonneg u A g) (sq_nonneg _)
  simp only [law, add_mul, div_mul_eq_mul_div, sum_add_distrib, ← sum_div, h] at hz
  constructor <;> linarith only [hz, hb, hv, hp]

/-- The overlap of two translates of the interval of powers has size at
least A+1. Repeated values of the powers cause no problem. -/
theorem small_power (u : G) (z : Fin k → EuclideanSpace ℝ G)
    (hz : energy ρ (powers u A) z ≤ 4) (j : ℕ) (hj : j ≤ A) :
    D z (u ^ j) ≤ 6 := by
  rw [energy_eq, powers_mean, div_le_iff₀ (by positivity)] at hz
  let f (i : ℕ) := D z (power u A i) ^ 2
  have hb (t : ℕ) (ht : t ≤ A) :
      (∑ i ∈ range (A+1), f (t+i)) ≤ 4 * (2*A+1 : ℝ) := by
    apply le_trans _ hz
    exact sum_le_sum_of_injOn (fun i => t+i)
      (fun _ _ _ _ h => Nat.add_left_cancel h)
      (by
        intro i hi
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (by have := mem_range.mp ha; omega))
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have h (i : ℕ) : D z (u ^ j) ^ 2 ≤ 2 * f (j+i) + 2 * f (0+i) := by
    have hc := D_mul z (power u A (j+i)) (power u A i)⁻¹
    have he : power u A (j+i) * (power u A i)⁻¹ = u ^ j := by
      unfold power
      rw [pow_add, mul_assoc (u ^ j) (u ^ i), mul_inv_cancel_right]
    rw [he, D_inv] at hc
    have hsq := pow_le_pow_left₀ (show 0 ≤ D z (u ^ j) from norm_nonneg _) hc 2
    rw [zero_add]
    unfold f
    linarith only [hsq, sq_nonneg (D z (power u A (j+i)) - D z (power u A i))]
  have hh := Finset.sum_le_sum (s := range (A+1)) fun i _ => h i
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, sum_add_distrib,
    ← mul_sum, ← mul_sum] at hh
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < A+1)
  linarith only [hh, hb j hj, hb 0 (Nat.zero_le _), Nat.cast_nonneg (α := ℝ) A]

theorem all_powers (u : G) (z : Fin k → EuclideanSpace ℝ G)
    (hz : energy ρ (powers u A) z ≤ 4) (hA : 0 < A) (j : ℕ) :
    D z (u ^ j) ≤ 6 * (1 + (j : ℝ) / A) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j ≤ A
    · exact (small_power u z hz _ hj).trans (by
        have h : 0 ≤ (j : ℝ) / A := by positivity
        linarith only [h])
    have hi := ih (j - A) (by omega)
    have h := D_mul z (u ^ (j-A)) (u ^ A)
    rw [← pow_add, Nat.sub_add_cancel (by omega)] at h
    rw [Nat.cast_sub (by omega), sub_div, div_self (by positivity)] at hi
    linarith only [hi, h, small_power u z hz A le_rfl]

omit [DecidableEq G] [Fintype G] in
theorem power_length (L : G → ℝ) (hL : ∀ x, 0 ≤ L x) (h1 : L 1 = 0)
    (hm : ∀ x y, L (x * y) ≤ L x + L y) (hi : ∀ x, L x⁻¹ = L x)
    (u : G) (i : ℕ) (hli : i < 2*A+1) :
    L (power u A i) ≤ (A : ℝ) * L u := by
  have hpow (m : ℕ) : L (u ^ m) ≤ (m : ℝ) * L u := by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (hm _ _).trans (add_le_add_left ih _)
  rcases le_total A i with h | h
  · have he : power u A i = u ^ (i - A) := by
      unfold power
      apply mul_right_cancel (b := u ^ A)
      rw [inv_mul_cancel_right, ← pow_add, Nat.sub_add_cancel h]
    rw [he]
    exact (hpow _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (hL u))
  · have he : power u A i = (u ^ (A - i))⁻¹ := by
      apply inv_injective
      apply mul_right_cancel (b := u ^ i)
      rw [power, mul_inv_rev, inv_inv, inv_inv, inv_mul_cancel_right,
        ← pow_add, Nat.sub_add_cancel h]
    rw [he, hi]
    exact (hpow _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (hL u))

omit [Fintype G] in
theorem law_radius (L : G → ℝ) (hL : ∀ x, 0 ≤ L x) (h1 : L 1 = 0)
    (hm : ∀ x y, L (x * y) ≤ L x + L y) (hi : ∀ x, L x⁻¹ = L x)
    (u : G) (v : G → ℝ) {R : ℝ} (hv : ∀ g, v g ≠ 0 → L g ≤ R)
    (hu : (A : ℝ) * L u ≤ R) (g : G) (hg : law v u A g ≠ 0) : L g ≤ R := by
  by_contra! bad
  have hn : g ≠ 1 := by
    rintro rfl
    exact bad.not_ge (h1.le.trans ((mul_nonneg (Nat.cast_nonneg _) (hL _)).trans hu))
  have hv₁ : v g = 0 := by_contra fun hn' => bad.not_ge (hv _ hn')
  have hv₂ : v g⁻¹ = 0 := by_contra fun hn' => bad.not_ge ((hi g).ge.trans (hv _ hn'))
  have hp : powers u A g = 0 := by
    unfold powers
    rw [sum_eq_zero, zero_div]
    intro i h
    have hne : power u A i ≠ g := by
      intro he
      apply bad.not_ge
      rw [← he]
      exact (power_length L hL h1 hm hi u i (mem_range.mp h)).trans hu
    simp [hne]
  simp [law, hn, hv₁, hv₂, hp] at hg

/-- The hypotheses on the opening walk are stated just in terms of ordinary
length. The constructed walk and the common vector need no extra assumptions. -/
theorem eventually_opening : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G],
    (Fintype.card G : ℝ) ≤ (n : ℝ) ^ n →
    ∀ (L : G → ℝ), (∀ g, 0 ≤ L g) → L 1 = 0 →
    (∀ g h, L (g * h) ≤ L g + L h) → (∀ g, L g⁻¹ = L g) →
    (∃ g, (n : ℝ) ^ (6.22 : ℝ) < L g) →
    ∀ (v : G → ℝ) (u : G) (A : ℕ), (∑ g, v g) = 1 → (∀ g, 0 ≤ v g) →
    (∀ g, v g ≠ 0 → L g ≤ (n : ℝ) ^ (1.626 : ℝ)) →
    0 < A → (A : ℝ) * L u ≤ (n : ℝ) ^ (1.626 : ℝ) →
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card G ∧ ∃ z : Fin k → EuclideanSpace ℝ G,
      energy ρ v z ≤ 4 ∧ (∀ j : ℕ, D z (u ^ j) ≤ 6 * (1 + (j : ℝ) / A)) ∧
      (∃ g : G, (n : ℝ) ^ (3.59 : ℝ) < D z g) ∧
      ∀ (q : G → ℝ) (M : ℕ) (s : ℝ), (∑ g, q g) = 1 → (K q).PosSemidef →
        (n : ℝ) * Real.log n ≤ M → (Fintype.card G : ℝ) * (K q ^ M) 1 1 ≤ 3 / 2 →
        energy ρ q z ≤ s ^ 2 → (n : ℝ) ^ (8.187 : ℝ) ≤ 6 * s ^ 2 * M := by
  filter_upwards [eventually_test] with n test
  intro G _ _ _ hcard L hL h1 hm hi hfar v u A hv hpos hlen hA hu
  let d (i j : G) := L (i * j⁻¹)
  have hd (i : G) : d i i = 0 := by simp [d, h1]
  have ht (i j l : G) : d i l ≤ d i j + d j l := by
    simpa [d, mul_assoc] using hm (i * j⁻¹) (j * l⁻¹)
  obtain ⟨g, hg⟩ := hfar
  obtain ⟨k, hk, hk', z, hz, hmove, htest⟩ := test hcard (law v u A) (law_mass v hv u A)
    (law_positive v hv hpos u A) (law_nonneg v hpos u A) d hd ht
    (fun i j => law_radius L hL h1 hm hi u v hlen hu (i * j⁻¹)) ⟨g, 1, by simpa [d] using hg⟩
  have hc := component_energy v hpos u A z hz
  exact ⟨k, hk, hk', z, hc.1, all_powers u z hc.2 hA, hmove, htest⟩

end Six.TraceLazy
