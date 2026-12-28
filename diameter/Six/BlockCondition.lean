import Six.BlockNext
import Mathlib.Analysis.InnerProductSpace.Basic

/-! A variational form of the quadratic cost for concatenation and
conditioning. See paper.tex 1772–1790 and 2785–2803. -/
namespace Six.BlockNext

open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {z : V} {A A' T T' U : Module.End ℝ V} {b c : ℝ}

/-- An upper bound on the quadratic cost, written so that a product telescopes.
For a self-adjoint contraction T, equality is attained at (I + T)⁻¹ z when
that inverse exists. -/
def Pass (T : Module.End ℝ V) (z : V) (b : ℝ) : Prop :=
  ∀ v, 8 * ⟪v - T v, z⟫_ℝ - 4 * (‖v‖ ^ 2 - ‖T v‖ ^ 2) ≤ b

theorem Pass.mul (ht : Pass T z b) (hu : Pass U z c) : Pass (T * U) z (b + c) := by
  intro v
  have h₁ := ht (U v)
  have h₂ := hu v
  change 8 * ⟪v - T (U v), z⟫_ℝ - 4 * (‖v‖ ^ 2 - ‖T (U v)‖ ^ 2) ≤ b + c
  simp only [inner_sub_left] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

theorem Pass.pow (ht : Pass T z b) (k : ℕ) : Pass (T ^ k) z (k * b) := by
  induction k with
  | zero =>
    intro v
    simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ht

/-- The relation T = A* A without a finite-dimensionality assumption. -/
def Gram (A T : Module.End ℝ V) : Prop :=
  ∀ x y, ⟪T x, y⟫_ℝ = ⟪A x, A y⟫_ℝ

def gap (A : Module.End ℝ V) (v : V) : ℝ :=
  ‖v‖ ^ 2 - ‖A v‖ ^ 2

/-- A second variational form suitable for conditioning. -/
def Budget (A : Module.End ℝ V) (z : V) (b : ℝ) : Prop :=
  ∀ y, 2 * gap A (z + y) - 4 * ‖y‖ ^ 2 ≤ b

theorem Gram.inner_gap (hg : Gram A T) (v : V) :
    ⟪v - T v, v⟫_ℝ = gap A v := by
  rw [inner_sub_left, hg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, gap]

theorem Gram.norm_gap (hg : Gram A T) (v : V) :
    ‖v - T v‖ ^ 2 + (‖v‖ ^ 2 - ‖T v‖ ^ 2) = 2 * gap A v := by
  rw [norm_sub_sq_real, real_inner_comm (T v) v, hg, real_inner_self_eq_norm_sq, gap]
  ring

theorem Gram.gap_sub (hg : Gram A T) (x v : V) :
    gap A (x - (2 : ℝ) • v) =
      gap A x - 4 * ⟪v - T v, x⟫_ℝ + 4 * gap A v := by
  simp only [gap, map_sub, map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), real_inner_smul_right, inner_sub_left]
  rw [hg, real_inner_comm v x, real_inner_comm (A v) (A x)]
  ring

/-- Completing the square gives the displacement form of the cost. -/
theorem Pass.budget (ht : Pass T z b) (hg : Gram A T) : Budget A z b := by
  intro y
  let x := z + y
  have h := ht ((1/2 : ℝ) • x)
  rw [map_smul, ← smul_sub, real_inner_smul_left, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at h
  have hxy : ⟪x - T x, z⟫_ℝ + ⟪x - T x, y⟫_ℝ = gap A x := by
    rw [← inner_add_right]
    exact hg.inner_gap x
  have hs := sq_nonneg ‖x - T x - (2 : ℝ) • y‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hs
  change 2 * gap A x - 4 * ‖y‖ ^ 2 ≤ b
  linarith only [h, hxy, hs, hg.norm_gap x]

theorem Budget.pass (hb : Budget A z b) (hg : Gram A T) (hc : ∀ x, 0 ≤ gap A x) :
    Pass T z b := by
  intro v
  have h := hc (z + (v - T v) - (2 : ℝ) • v)
  rw [hg.gap_sub, inner_add_right, real_inner_self_eq_norm_sq] at h
  linarith only [h, hb (v - T v), hg.norm_gap v]

/-- The unconditioned transition is a sandwich of two equal powers around
the uniform step squared. -/
theorem pass_before_conditioning {i j : Fin 4} (hij : i ≤ j) {s : ℝ} (hs : 0 < s)
    (ht : Pass T z (s ^ 2 / d i))
    (hu : Pass U z (2.415 * ((scale i j * s) ^ 2 / (D j ^ 2 * d j)))) :
    Pass (T ^ copies i j * U * T ^ copies i j) z
      (0.999 * ((scale i j * s) ^ 2 / d j)) := by
  have hh := ht.pow (copies i j)
  intro v
  refine (((hh.mul hu).mul hh) v).trans ?_
  linarith only [scaled_cost hij hs (le_refl 2.415)]

section Law

variable {ι : Type*} [Fintype ι]
variable {f : ι → Module.End ℝ V} {q q' : ι → ℝ}

/-- A finite law on linear isometries, together with its mean operator. -/
structure Walk (f : ι → Module.End ℝ V) (q : ι → ℝ) (A : Module.End ℝ V) : Prop where
  nonneg : ∀ i, 0 ≤ q i
  total : ∑ i, q i = 1
  isometry : ∀ i x, ‖f i x‖ = ‖x‖
  mean : ∀ x, A x = ∑ i, q i • f i x

theorem Walk.variance (h : Walk f q A) (x u : V) :
    ∑ i, q i * ‖f i x - u‖ ^ 2 = gap A x + ‖A x - u‖ ^ 2 := by
  have hmean : ∑ i, q i * ⟪f i x, u⟫_ℝ = ⟪A x, u⟫_ℝ := by
    rw [h.mean, sum_inner]
    simp only [real_inner_smul_left]
  simp only [norm_sub_sq_real, h.isometry, mul_add, mul_sub,
    show ∀ i, q i * (2 * ⟪f i x, u⟫_ℝ) = 2 * (q i * ⟪f i x, u⟫_ℝ) by
      intro i; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, h.total, hmean, gap]
  ring

theorem Walk.gap_nonneg (h : Walk f q A) (x : V) : 0 ≤ gap A x := by
  have hv := h.variance x (A x)
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hv
  rw [← hv]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (h.nonneg i) (sq_nonneg _)

/-- Centering both laws at the original mean costs at most a single factor
of the retained probability in their displacement forms. -/
theorem Walk.condition_gap (h : Walk f q A) (h' : Walk f q' A') {p : ℝ}
    (hp : 0 ≤ p) (hdom : ∀ i, p * q' i ≤ q i) (x : V) :
    p * gap A' x ≤ gap A x := by
  have hv := h.variance x (A x)
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hv
  calc
    _ ≤ p * (gap A' x + ‖A' x - A x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hp
    _ = ∑ i, p * (q' i * ‖f i x - A x‖ ^ 2) := by
      rw [← h'.variance, Finset.mul_sum]
    _ ≤ ∑ i, q i * ‖f i x - A x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _)
    _ = _ := hv

theorem gap_interp (A : Module.End ℝ V) (x y : V) (t : ℝ) (ht : 0 ≤ t) :
    gap A (x + t • y) =
      (1 - t) * gap A x + t * gap A (x + y) - t * (1 - t) * gap A y := by
  simp only [gap, map_add, map_smul, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  ring

/-- The numerical slack 0.001 absorbs conditioning with retained probability
at least 0.9999. Testing at a contracted vector avoids operator inversion. -/
theorem Budget.condition (hb : Budget A z (0.999 * b)) (hb0 : 0 ≤ b)
    (h : Walk f q A) (h' : Walk f q' A') {p : ℝ}
    (hp : 0.9999 ≤ p) (hdom : ∀ i, p * q' i ≤ q i) :
    Budget A' z b := by
  intro y
  have hd : 0.9999 * gap A' (z + y) ≤ gap A (z + y) :=
    (mul_le_mul_of_nonneg_right hp (h'.gap_nonneg _)).trans
      (h.condition_gap h' (by linarith) hdom _)
  have hy : gap A y ≤ ‖y‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  have hh := hb ((0.9995 : ℝ) • y)
  rw [gap_interp _ _ _ _ (by norm_num), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.9995)] at hh
  linarith only [hh, hd, hy, h.gap_nonneg z, sq_nonneg ‖y‖, hb0]

/-- Transition for quadratic costs, from arbitrary row i to any later or equal
row j. The two Gram relations identify the unconditioned and conditioned
walks. The hypotheses give the preceding quadratic cost, the cost of the
uniform step squared, and the retained mass. -/
theorem pass_next_block {i j : Fin 4} (hij : i ≤ j) {s : ℝ} (hs : 0 < s)
    (ht : Pass T z (s ^ 2 / d i))
    (hu : Pass U z (2.415 * ((scale i j * s) ^ 2 / (D j ^ 2 * d j))))
    (h : Walk f q A) (h' : Walk f q' A')
    (hg : Gram A (T ^ copies i j * U * T ^ copies i j)) (hg' : Gram A' T')
    {p : ℝ} (hp : 0.9999 ≤ p) (hdom : ∀ i, p * q' i ≤ q i) :
    Pass T' z ((scale i j * s) ^ 2 / d j) :=
  (((pass_before_conditioning hij hs ht hu).budget hg).condition
    (by positivity) h h' hp hdom).pass hg' h'.gap_nonneg

end Law

end

end Six.BlockNext
