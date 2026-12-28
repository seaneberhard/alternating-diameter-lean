import Six.BlockNext
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity

/-!
# Choosing the entropy test in a power block

Paper.tex, lines 2807–2833. The last admissible earlier block is within
200 steps. At most 280 powers of the mesh ratio are needed, including
transitions at which the radius is doubled.
-/

namespace Six.BlockGrid
open Real Six.BlockNext

noncomputable section

def mesh (h : ℕ) : ℝ := 4 * 1.015 ^ h

def trials (i : Fin 4) (y : ℝ) : ℕ :=
  min (M i / 2) (max (d i / 2) ⌊(d i : ℝ) * y^2 / 40 + 1/2⌋₊)

def P (i : Fin 4) (y : ℝ) : ℝ :=
  36 - 666 * (trials i y : ℝ) / ((d i : ℝ) * y^2)

theorem d_ge (i : Fin 4) : 4 ≤ d i := by fin_cases i <;> decide

theorem trials_range (i : Fin 4) (y : ℝ) :
    d i ≤ 2 * trials i y ∧ 2 * trials i y ≤ M i := by
  have he : d i = 2 * (d i / 2) := by fin_cases i <;> decide
  have hdM : d i / 2 ≤ M i / 2 := Nat.div_le_div_right (d_lt_M i).le
  constructor
  · calc
      d i = 2 * (d i / 2) := he
      _ ≤ _ := Nat.mul_le_mul_left 2 (le_min hdM (le_max_left _ _))
  · exact (Nat.mul_le_mul_left 2 (min_le_left _ _)).trans (Nat.mul_div_le _ _)

/-- The floor can add at most a half. For three or more trials this is
absorbed by the gap between 40 and 32. -/
theorem trials_le (i : Fin 4) {y : ℝ} (hy : 4 ≤ y) :
    32 * (trials i y : ℝ) ≤ (d i : ℝ) * y^2 := by
  have hd : (4 : ℝ) ≤ d i := by exact_mod_cast d_ge i
  have hy' : 16 ≤ y^2 := by nlinarith
  have hdy : 64 ≤ (d i : ℝ) * y^2 := by nlinarith
  by_cases hm : trials i y ≤ 2
  · have hm' : (trials i y : ℝ) ≤ 2 := by exact_mod_cast hm
    linarith only [hdy, hm']
  have hm' : (3 : ℝ) ≤ trials i y := by exact_mod_cast (show 3 ≤ trials i y by omega)
  have h := min_le_right (M i / 2)
    (max (d i / 2) ⌊(d i : ℝ) * y^2 / 40 + 1/2⌋₊)
  change trials i y ≤ _ at h
  rcases le_max_iff.mp h with h | h
  · have hd' : 2 * (trials i y : ℝ) ≤ d i := by exact_mod_cast (show 2 * trials i y ≤ d i by omega)
    linarith only [hd', mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α := ℝ) (d i))]
  · have hf := (Nat.cast_le (α := ℝ) |>.mpr h).trans (Nat.floor_le (by positivity))
    linarith only [hf, hm']

theorem P_lower (i : Fin 4) {y : ℝ} (hy : 4 ≤ y) : 15.1875 ≤ P i y := by
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hy' : 0 < y := by linarith
  unfold P
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith only [trials_le i hy]

theorem z_bounds (i : Fin 4) {y : ℝ} (hy : 4 ≤ y) {k : ℕ}
    (hk : k = 2 * trials i y) (hkM : k < M i) :
    16.65*(k:ℝ)/((k:ℝ)+1) ≤ 333*(k:ℝ)/((d i : ℝ)*y^2) ∧
      333*(k:ℝ)/((d i : ℝ)*y^2) ≤ 20.8125 := by
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hy' : 0 < y := by linarith
  have hk' : (k : ℝ) = 2 * (trials i y : ℝ) := by exact_mod_cast hk
  constructor
  · have he : M i = 2 * (M i / 2) := by fin_cases i <;> decide
    have ht : trials i y < M i / 2 := by omega
    have hf : ⌊(d i : ℝ) * y^2 / 40 + 1/2⌋₊ ≤ trials i y := by
      unfold trials at ht ⊢
      omega
    have h := Nat.lt_floor_add_one ((d i : ℝ) * y^2 / 40 + 1/2)
    have hf' := Nat.cast_le (α := ℝ) |>.mpr hf
    have hdy : (d i : ℝ)*y^2 ≤ 20 * ((k:ℝ)+1) := by linarith only [h, hf', hk']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hdy (Nat.cast_nonneg (α := ℝ) k)]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [trials_le i hy, hk']

theorem mesh_ge (h : ℕ) : 4 ≤ mesh h :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

theorem mesh_exists {v : ℝ} (hv : 4 ≤ v) (hv' : v < 4 * 64.44) :
    ∃ h : ℕ, h < 280 ∧ mesh h ≤ v ∧ v < 1.015 * mesh h := by
  obtain ⟨h, hh, hh'⟩ := exists_nat_pow_near
    (show 1 ≤ v/4 by linarith) (show (1 : ℝ) < 1.015 by norm_num)
  have he : h < 280 := by
    by_contra! hge
    have hpow : (64.44 : ℝ) ≤ 1.015 ^ 280 := by
      rw [show 280 = 20 * 14 from rfl, pow_mul]
      have hu : (1.3468 : ℝ) ≤ 1.015^20 := by norm_num
      exact le_trans (by norm_num : (64.44 : ℝ) ≤ 1.3468^14)
        (pow_le_pow_left₀ (by norm_num) hu 14)
    have hbad := hpow.trans ((pow_le_pow_right₀ (by norm_num) hge).trans hh)
    linarith only [hbad, hv']
  rw [pow_succ] at hh'
  refine ⟨h, he, ?_, ?_⟩ <;> unfold mesh <;> linarith only [hh, hh']

def radius (s : ℝ) (i : Fin 4) : ℝ :=
  s / (112 * D i * Real.sqrt (d i))

private theorem radius_bounds (i : Fin 4) {s : ℝ} (hs : 0 < s) :
    s / 20160 ≤ radius s i ∧ radius s i < 4*s := by
  have hd : (4 : ℝ) ≤ d i := by exact_mod_cast d_ge i
  have hd' : (d i : ℝ) ≤ 128 := by exact_mod_cast d_le i
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (d i))
  have hlo : 2 ≤ Real.sqrt (d i) := by nlinarith [Real.sqrt_nonneg (d i)]
  have hhi : Real.sqrt (d i) ≤ 12 := by nlinarith
  have hD : 1 ≤ D i ∧ D i ≤ 15 := by fin_cases i <;> norm_num [D]
  have hp : 1 ≤ 112 * D i * Real.sqrt (d i) := by nlinarith [hD.1]
  have hup : 112 * D i * Real.sqrt (d i) ≤ 20160 := by nlinarith [hD.2]
  refine ⟨div_le_div_of_nonneg_left hs.le (zero_lt_one.trans_le hp) hup, ?_⟩
  unfold radius
  exact lt_of_le_of_lt (div_le_self hs.le hp) (by linarith)

theorem scale_bounds (i k : Fin 4) : 2 ≤ scale i k ∧ scale i k ≤ 64.44 := by
  fin_cases i <;> fin_cases k <;> norm_num [scale, S]

private theorem factor_200 : (4 : ℝ) * 20160 * Real.exp 100 ≤ 2 ^ 200 := by
  have he : Real.exp 100 ≤ 3^100 := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  linarith only [he]

section
variable {s : ℕ → ℝ} {row : ℕ → Fin 4} {j : ℕ} {r : ℝ}

theorem scale_growth (hs : ∀ k, k ≤ j → 0 < s k)
    (hstep : ∀ k, k < j → s (k+1) = scale (row k) (row (k+1)) * s k)
    {b : ℕ} (hb : b ≤ j) :
    (2 : ℝ) ^ (j-b) * s b ≤ s j := by
  induction j, hb using Nat.le_induction with
  | base => simp
  | succ k hbk ih =>
    have hk := ih (fun i hi => hs i (Nat.le_succ_of_le hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    rw [Nat.succ_sub hbk, pow_succ', mul_assoc, hstep k (Nat.lt_succ_self k)]
    exact (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (scale_bounds _ _).1 (hs k (Nat.le_succ k)).le)

/-- A ball in the integration window selects a latest admissible block. -/
theorem latest (hj : 200 ≤ j) (hs : ∀ k, k ≤ j → 0 < s k)
    (hstep : ∀ k, k < j → s (k+1) = scale (row k) (row (k+1)) * s k)
    (hr : Real.exp (-100) * radius (s j) (row j) ≤ r)
    (hr' : r ≤ radius (s j) (row j)) :
    ∃ b, j - 200 ≤ b ∧ b < j ∧ (∀ k, b < k → k ≤ j → r < 4 * s k) ∧
      4 ≤ r / s b ∧ r / s b < 4 * scale (row b) (row (b+1)) := by
  classical
  have hs' := hs j le_rfl
  have low : 4 * s (j-200) ≤ r := by
    have grow := scale_growth hs hstep (Nat.sub_le j 200)
    rw [show j - (j - 200) = 200 by omega] at grow
    apply le_trans _ hr
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    apply le_trans _ (radius_bounds (row j) hs').1
    rw [le_div_iff₀ (by norm_num)]
    have hf := mul_le_mul_of_nonneg_right factor_200 (hs _ (Nat.sub_le j 200)).le
    linarith only [hf, grow]
  let F := (Finset.range (j+1)).filter (fun k => 4 * s k ≤ r)
  have hmem : ∀ k, k ∈ F ↔ k ≤ j ∧ 4 * s k ≤ r := by simp [F]
  have h0 := (hmem (j-200)).mpr ⟨Nat.sub_le _ _, low⟩
  have hn : F.Nonempty := ⟨_, h0⟩
  let b := F.max' hn
  have hb := (hmem b).mp (F.max'_mem hn)
  have hbj : b < j := by
    have hne : b ≠ j := by
      intro he
      have h1 := hb.2
      rw [he] at h1
      exact (not_lt_of_ge (h1.trans hr')) (radius_bounds (row j) hs').2
    exact lt_of_le_of_ne hb.1 hne
  have hlast : ∀ k, b < k → k ≤ j → r < 4 * s k := by
    intro k hbk hkj
    by_contra! hk
    exact (not_le_of_gt hbk) (Finset.le_max' F k ((hmem k).mpr ⟨hkj, hk⟩))
  refine ⟨b, Finset.le_max' _ _ h0, hbj, hlast, (le_div_iff₀ (hs b hb.1)).mpr hb.2, ?_⟩
  rw [div_lt_iff₀ (hs b hb.1), mul_assoc, ← hstep b hbj]
  exact hlast _ (Nat.lt_succ_self b) hbj

theorem entropy_grid (hj : 200 ≤ j) (hs : ∀ k, k ≤ j → 0 < s k)
    (hstep : ∀ k, k < j → s (k+1) = scale (row k) (row (k+1)) * s k)
    (hr : Real.exp (-100) * radius (s j) (row j) ≤ r)
    (hr' : r ≤ radius (s j) (row j)) :
    ∃ b h : ℕ, j - 200 ≤ b ∧ b < j ∧ h < 280 ∧
      mesh h ≤ r / s b ∧ r / s b < 1.015 * mesh h ∧
      mesh h < 4 * scale (row b) (row (b+1)) ∧
      d (row b) ≤ 2 * trials (row b) (mesh h) ∧ 2 * trials (row b) (mesh h) ≤ M (row b) ∧
      15 < P (row b) (mesh h) := by
  obtain ⟨b, hbj, hb, _, hlow, hhigh⟩ := latest hj hs hstep hr hr'
  obtain ⟨h, hh, hy, hy'⟩ := mesh_exists hlow
    (hhigh.trans_le (mul_le_mul_of_nonneg_left (scale_bounds _ _).2 (by norm_num)))
  exact ⟨b, h, hbj, hb, hh, hy, hy', hy.trans_lt hhigh, (trials_range _ _).1,
    (trials_range _ _).2, lt_of_lt_of_le (by norm_num) (P_lower _ (mesh_ge h))⟩

end
end
end Six.BlockGrid
