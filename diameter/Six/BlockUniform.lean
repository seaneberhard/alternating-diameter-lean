import Six.BlockCondition

/-! The uniform factor and the displacement cutoff in paper.tex 1772–1790,
2785–2803. All sums are finite. -/
namespace Six.BlockNext
open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {z : V} {A A' T T' U : Module.End ℝ V} {b c : ℝ}

/-- Symmetry of the mean walk on the real representation. -/
def Sym (U : Module.End ℝ V) : Prop := ∀ x y, ⟪U x, y⟫_ℝ = ⟪x, U y⟫_ℝ

theorem Gram.sym (hg : Gram A T) : Sym T := by
  intro x y
  rw [hg, real_inner_comm (T y) x, hg, real_inner_comm]

theorem Sym.pow (hu : Sym U) (k : ℕ) : Sym (U ^ k) := by
  induction k with
  | zero => intro x y; simp
  | succ k ih =>
    intro x y
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    exact (hu ((U ^ k) x) y).trans (ih x (U y))

theorem Sym.square (hu : Sym U) : Gram U (U * U) := fun x y => hu (U x) y

theorem Sym.sandwich (hu : Sym U) (ht : Sym T) (k : ℕ) :
    Gram (U * T ^ k) (T ^ k * (U * U) * T ^ k) := by
  intro x y
  exact ((ht.pow k) (U (U ((T ^ k) x))) y).trans (hu _ _)

/-- A sum of squares certificate for the scalar inequality underlying
the cost of the uniform factor squared. The shifted vector
w = (U − 0.4143 I)z is chosen near the optimizer. -/
theorem Sym.uniform_aux (hu : Sym U) (hc : ∀ v, 0 ≤ gap U v) (z : V) :
    ‖(4 : ℝ) • z - (U z + U (U z))‖ ^ 2 + ‖z + U z‖ ^ 2 ≤
      4 * (2 * ‖z‖ ^ 2 + 2.415 * (‖z‖ ^ 2 - ⟪U z, z⟫_ℝ)) := by
  have hd (v : V) : 0 ≤ ‖v‖ ^ 2 - ⟪U v, v⟫_ℝ := by
    have hh := hc v
    unfold gap at hh
    linarith only [hh, sq_nonneg ‖U v - v‖, norm_sub_sq_real (U v) v]
  let w := U z - (0.4143 : ℝ) • z
  have hz := hd z
  have hw := hd w
  have h₁ := hc z
  have h₂ := hc w
  have he : ⟪U (U z), z⟫_ℝ = ‖U z‖ ^ 2 :=
    (hu (U z) z).trans (real_inner_self_eq_norm_sq _)
  simp only [w, gap, map_sub, map_smul, norm_sub_sq_real, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.4143),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), inner_sub_left, inner_sub_right,
    inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (U z) z,
    real_inner_comm (U (U z)) z, real_inner_comm (U (U z)) (U z), he] at hw h₁ h₂ ⊢
  linarith only [hz, hw, h₁, h₂]

theorem Sym.uniform_budget (hu : Sym U) (hc : ∀ v, 0 ≤ gap U v)
    (hcost : 2 * (‖z‖ ^ 2 - ⟪U z, z⟫_ℝ) ≤ b) :
    Budget U z (2.415 * b) := by
  intro y
  let x := z + y
  let v := (4 : ℝ) • z - (U z + U (U z))
  let w := z + U z
  have h₁ : ‖v‖ ^ 2 + ‖w‖ ^ 2 ≤ 4 * (2 * ‖z‖ ^ 2 +
      2.415 * (‖z‖ ^ 2 - ⟪U z, z⟫_ℝ)) := hu.uniform_aux hc z
  have h₂ : ⟪x, v⟫_ℝ + ⟪U x, w⟫_ℝ = 4 * ⟪x, z⟫_ℝ := by
    rw [hu]
    simp only [w, v, map_add, inner_sub_right, real_inner_smul_right]
    ring
  have h₃ := sq_nonneg ‖(2 : ℝ) • x - v‖
  have h₄ := sq_nonneg ‖(2 : ℝ) • U x - w‖
  have h₅ : ‖y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖z‖ ^ 2 := by
    rw [← norm_sub_sq_real, show x - z = y by simp [x]]
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), real_inner_smul_left] at h₃ h₄
  change 2 * (‖x‖ ^ 2 - ‖U x‖ ^ 2) - 4 * ‖y‖ ^ 2 ≤ _
  linarith only [h₁, h₂, h₃, h₄, h₅, hcost]

/-- Testing at z/2 bounds the mean squared displacement. -/
theorem Pass.displacement (ht : Pass T z b) :
    2 * (‖z‖ ^ 2 - ⟪T z, z⟫_ℝ) ≤ b := by
  have hh := ht ((1/2 : ℝ) • z)
  rw [map_smul, ← smul_sub, real_inner_smul_left, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at hh
  linarith only [hh, sq_nonneg ‖T z - z‖, norm_sub_sq_real (T z) z]

theorem Gram.nonneg (hg : Gram A T) (ha : ∀ x, 0 ≤ gap A x) (v : V) :
    0 ≤ gap T v := by
  have hs := sq_nonneg ‖A v - A (T v)‖
  rw [norm_sub_sq_real, ← hg, real_inner_self_eq_norm_sq] at hs
  have h₁ := ha v
  have h₂ := ha (T v)
  unfold gap at *
  linarith only [hs, h₁, h₂]

theorem gap_pow_nonneg (ht : ∀ x, 0 ≤ gap T x) (k : ℕ) (v : V) :
    0 ≤ gap (T ^ k) v := by
  induction k with
  | zero => simp [gap]
  | succ k ih =>
    rw [pow_succ']
    have hh := ht ((T ^ k) v)
    unfold gap at *
    change 0 ≤ ‖v‖ ^ 2 - ‖T ((T ^ k) v)‖ ^ 2
    linarith only [hh, ih]

theorem Sym.product_displacement (hu : Sym U) (hU : 0 ≤ gap U z)
    (hT : 0 ≤ gap T z) :
    2 * (‖z‖ ^ 2 - ⟪(U * T) z, z⟫_ℝ) ≤
      2 * (2 * (‖z‖ ^ 2 - ⟪U z, z⟫_ℝ) + 2 * (‖z‖ ^ 2 - ⟪T z, z⟫_ℝ)) := by
  have hs := sq_nonneg ‖T z + U z - (2 : ℝ) • z‖
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, inner_add_left,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hs
  unfold gap at hU hT
  rw [show (U * T) z = U (T z) by rfl, hu]
  linarith only [hU, hT, hs]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {f : ι → Module.End ℝ V} {q q' : ι → ℝ}
variable {g : κ → Module.End ℝ V} {w : κ → ℝ}

theorem Walk.displacement (h : Walk f q A) (z : V) :
    ∑ i, q i * ‖f i z - z‖ ^ 2 = 2 * (‖z‖ ^ 2 - ⟪A z, z⟫_ℝ) := by
  rw [h.variance, gap, norm_sub_sq_real]
  ring

theorem Walk.displacement_le (h : Walk f q A) (hball : ∀ i, q i ≠ 0 → ‖f i z - z‖ ^ 2 ≤ b) :
    2 * (‖z‖ ^ 2 - ⟪A z, z⟫_ℝ) ≤ b := by
  rw [← h.displacement]
  calc
    _ ≤ ∑ i, q i * b := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : q i = 0
      · simp [hi]
      exact mul_le_mul_of_nonneg_left (hball i hi) (h.nonneg i)
    _ = b := by rw [← Finset.sum_mul, h.total, one_mul]

theorem Walk.pass_uniform (h : Walk f q U) (hu : Sym U)
    (hball : ∀ i, q i ≠ 0 → ‖f i z - z‖ ^ 2 ≤ b) :
    Pass (U * U) z (2.415 * b) :=
  (hu.uniform_budget h.gap_nonneg (h.displacement_le hball)).pass hu.square h.gap_nonneg

theorem next_displacement {i j : Fin 4} (hij : i ≤ j) {s : ℝ} (hs : 0 < s)
    (ht : Pass T z (s ^ 2 / d i)) (hc : ∀ x, 0 ≤ gap T x)
    (hu : Sym U) (hw : Walk g w U)
    (hball : ∀ l, w l ≠ 0 → ‖g l z - z‖ ^ 2 ≤ (scale i j * s) ^ 2 / (D j ^ 2 * d j))
    (h : Walk f q (U * T ^ copies i j)) :
    ∑ l, q l * ‖f l z - z‖ ^ 2 ≤ (scale i j * s) ^ 2 / d j := by
  rw [h.displacement]
  have hh := hu.product_displacement (hw.gap_nonneg z) (gap_pow_nonneg hc (copies i j) z)
  have hz : 0 ≤ (scale i j * s) ^ 2 / d j := by positivity
  linarith only [hh, hz, (ht.pow (copies i j)).displacement, hw.displacement_le hball,
    scaled_cost hij hs (show (2 : ℝ) ≤ 2.415 by norm_num)]

/-- All hypotheses concerning the intermediate uniform cost and the
unconditioned Gram operator are now discharged. -/
theorem next_quadratic {i j : Fin 4} (hij : i ≤ j) {s : ℝ} (hs : 0 < s)
    (ht : Pass T z (s ^ 2 / d i)) (hT : Sym T)
    (hu : Sym U) (hw : Walk g w U)
    (hball : ∀ l, w l ≠ 0 → ‖g l z - z‖ ^ 2 ≤ (scale i j * s) ^ 2 / (D j ^ 2 * d j))
    (h : Walk f q (U * T ^ copies i j)) (h' : Walk f q' A')
    (hg' : Gram A' T') {p : ℝ} (hp : 0.9999 ≤ p) (hdom : ∀ i, p * q' i ≤ q i) :
    Pass T' z ((scale i j * s) ^ 2 / d j) :=
  pass_next_block hij hs ht (hw.pass_uniform hu hball) h h'
    (hu.sandwich hT (copies i j)) hg' hp hdom

end

end Six.BlockNext
