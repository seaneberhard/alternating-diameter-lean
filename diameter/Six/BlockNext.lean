import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Starting a power block partway through. The parameters are from paper.tex
2741–2759, with the fourth interval extended to 0.125 as in 3244–3246. -/

namespace Six.BlockNext

noncomputable section

def d : Fin 4 → ℕ := ![128, 32, 8, 4]
def M : Fin 4 → ℕ := ![131072, 512, 64, 24]
def S : Fin 4 → ℝ := ![32.22, 4.04, 2.9, 2.55]
def D : Fin 4 → ℝ := ![15, 14, 7.5, 5.75]
def B : Fin 4 → ℝ := ![0.0482, 0.056, 0.0631, 0.0696]
def a : Fin 4 → ℝ := ![0.0964, 0.111, 0.1205, 0.126]
def C : Fin 4 → ℝ := ![1.005, 1.015, 1.055, 1.113]
def nu : Fin 4 → ℝ := ![1.42, 1.168, 1.14, 1.126]

def scale (i j : Fin 4) : ℝ := if i = j then S i else 2 * S i
def copies (i j : Fin 4) : ℕ := M i / (2 * d j)

theorem d_pos (i : Fin 4) : 0 < d i := by fin_cases i <;> decide
theorem d_le (i : Fin 4) : d i ≤ 128 := by fin_cases i <;> decide
theorem d_lt_M (i : Fin 4) : d i < M i := by fin_cases i <;> decide
theorem M_le (i : Fin 4) : M i ≤ 131072 := by fin_cases i <;> decide
theorem S_pos (i : Fin 4) : 0 < S i := by fin_cases i <;> norm_num [S]
theorem D_pos (i : Fin 4) : 0 < D i := by fin_cases i <;> norm_num [D]
theorem B_pos (i : Fin 4) : 0 < B i := by fin_cases i <;> norm_num [B]
theorem C_pos (i : Fin 4) : 0 < C i := by fin_cases i <;> norm_num [C]
theorem scale_pos (i j : Fin 4) : 0 < scale i j := by
  have hs := S_pos i
  unfold scale
  split <;> positivity

variable {i j : Fin 4}

/-- Every nondecreasing pair of rows works, even if a row is skipped. -/
theorem copies_exact (hij : i ≤ j) : copies i j * (2 * d j) = M i := by
  fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)

theorem cost_lt (hij : i ≤ j) :
    (M i : ℝ) / (d i * scale i j ^ 2) + 2.415 / D j ^ 2 < 0.999 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | norm_num [M, d, scale, S, D]

/-- Lines 2785–2796. There are two copies of the previous walk raised to
`copies i j`. Use `k = 2.415` for the quadratic form and `k = 2` for length. -/
theorem scaled_cost (hij : i ≤ j) {s k : ℝ} (hs : 0 < s) (hk : k ≤ 2.415) :
    2 * (copies i j : ℝ) * (s ^ 2 / d i) +
      k * ((scale i j * s) ^ 2 / (D j ^ 2 * d j)) <
        0.999 * ((scale i j * s) ^ 2 / d j) := by
  have hdi : 0 < (d i : ℝ) := by exact_mod_cast d_pos i
  have hdj : 0 < (d j : ℝ) := by exact_mod_cast d_pos j
  have hD := D_pos j
  have hS := scale_pos i j
  have hM : (copies i j : ℝ) * (2 * (d j : ℝ)) = M i := by
    exact_mod_cast copies_exact hij
  have hcost : (M i : ℝ) / (d i * scale i j ^ 2) + k / D j ^ 2 < 0.999 :=
    lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_right hk (sq_nonneg _))) (cost_lt hij)
  have hmul := mul_lt_mul_of_pos_right hcost
    (show 0 < (scale i j * s) ^ 2 / d j by positivity)
  rw [← hM] at hmul
  convert hmul using 1
  field_simp

/-- Ordinary length allows the smaller coefficient 2 in the uniform term. -/
theorem ordinary_length (hij : i ≤ j) {s R prev nxt : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    (hprev : prev ≤ R * (s ^ 2 / d i))
    (hadd : nxt ≤ 2 * (copies i j : ℝ) * prev +
      2 * R * ((scale i j * s) ^ 2 / (D j ^ 2 * d j))) :
    nxt ≤ R * ((scale i j * s) ^ 2 / d j) := by
  have hz : 0 ≤ (scale i j * s) ^ 2 / d j := by positivity
  have hk := scaled_cost hij hs (show (2 : ℝ) ≤ 2.415 by norm_num)
  have hk' := mul_le_mul_of_nonneg_left
    (show 2 * (copies i j : ℝ) * (s ^ 2 / d i) +
      2 * ((scale i j * s) ^ 2 / (D j ^ 2 * d j)) ≤ (scale i j * s) ^ 2 / d j
      by linarith only [hk, hz]) hR
  have hm := mul_le_mul_of_nonneg_left hprev (show 0 ≤ 2 * (copies i j : ℝ) by positivity)
  linarith only [hadd, hk', hm]

/-- Lines 2789–2791. The displacement cutoff on individual words suffices
through the last of the tested powers, taking `k = n^0.001`. -/
theorem support_radius (i : Fin 4) {s k : ℝ} (hs : 0 ≤ s) (hk : 262144 ≤ k) :
    2 * (M i : ℝ) * (s * k / Real.sqrt (d i)) ≤ s * k ^ 2 := by
  have hk0 : 0 ≤ k := by linarith
  have hd : (1 : ℝ) ≤ d i := by exact_mod_cast d_pos i
  have hsq : 1 ≤ Real.sqrt (d i) := by simpa using Real.sqrt_le_sqrt hd
  have hM : (M i : ℝ) ≤ 131072 := by exact_mod_cast M_le i
  calc
    _ ≤ k * (s * k) := mul_le_mul (by linarith only [hk, hM])
      (div_le_self (by positivity) hsq) (by positivity) hk0
    _ = _ := by ring

/-- Lines 2797–2803. Bernoulli's inequality absorbs the loss from conditioning
a product of `2 * d i` laws, uniformly over the four rows. -/
theorem conditioned_trace (i : Fin 4) {p F η : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hη : 384 * (1 - p) ≤ η)
    (hcount : p ^ (2 * d i) * F ≤ 3 / 2 - η) : F ≤ 3 / 2 := by
  have hbern := one_add_mul_sub_le_pow (show -1 ≤ p from by linarith) (2 * d i)
  have hd : ((2 * d i : ℕ) : ℝ) ≤ 256 := by
    exact_mod_cast (show 2 * d i ≤ 256 from by have := d_le i; omega)
  apply le_of_mul_le_mul_left _ (pow_pos hp (2 * d i))
  linarith only [hη, hcount, hbern, mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hp1)]

/-- The volume surplus from line 2783 absorbs the normalization of the
conditioned law. Here `T = t_j * log n`, and the left side is its squared mass
at the identity after convolution with its reverse. -/
theorem conditioned_atom (i : Fin 4) {α : Type*} [Fintype α]
    {p E T : ℝ} (hp : 0.9999 ≤ p) (hT : 2 ≤ T)
    (hE : (nu i + 0.0001) * T ≤ E)
    (Z : α → ℝ) (hz : ∀ x, 0 ≤ Z x) (hz1 : ∑ x, Z x = 1)
    (he : ∀ x, p * Z x ≤ Real.exp (-E)) :
    ∑ x, Z x ^ 2 ≤ Real.exp (-(nu i * T)) := by
  have hvol : 1 ≤ p * Real.exp (E - nu i * T) := by
    have ht := Real.add_one_le_exp (E - nu i * T)
    have hu : 1.0002 ≤ Real.exp (E - nu i * T) := by linarith
    have := mul_le_mul hp hu (by norm_num : (0 : ℝ) ≤ 1.0002)
      (by linarith : 0 ≤ p)
    linarith
  have hbound (x : α) : Z x ≤ Real.exp (-(nu i * T)) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < p)
    refine (he x).trans ?_
    have h := mul_le_mul_of_nonneg_right hvol (Real.exp_pos (-E)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, show E - nu i * T + -E = -(nu i * T) by ring] at h
    exact h
  calc
    ∑ x, Z x ^ 2 ≤ ∑ x, Z x * Real.exp (-(nu i * T)) := by
      apply Finset.sum_le_sum
      intro x _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hbound x) (hz x)
    _ = _ := by rw [← Finset.sum_mul, hz1, one_mul]

end

end Six.BlockNext
