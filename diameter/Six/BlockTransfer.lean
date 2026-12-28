import Six.BlockLaw
import Six.BlockUniform
import Six.WalkPotential

/-! Transition for the law constructed in paper.tex 2781–2803. -/
namespace Six.BlockNext
open Finset Six.WalkCondition Six.WalkOrbit Six.WalkKernel Six.WalkPotential
open scoped InnerProductSpace
noncomputable section

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {μ : G → ℝ} {W : Finset G} {i j : Fin 4}
variable (ρ : G → V →ₗᵢ[ℝ] V) (hρ : ∀ (g h : G) (x : V), ρ (g * h) x = ρ g (ρ h x))

theorem pass_iff_step {A : Module.End ℝ V} {z : V} {b : ℝ} :
    Pass A z b ↔ StepBound A z b := by
  simp only [Pass, StepBound, sub_le_iff_le_add', add_comm]

omit [Group G] [DecidableEq G] in
theorem mean_walk (hμ : IsLaw μ) :
    Walk (fun u => (ρ u).toLinearMap) μ (meanOp ρ μ) :=
  ⟨hμ.1, hμ.2, fun i v => (ρ i).norm_map v, mean_apply ρ μ⟩

include hρ

omit [Fintype G] [DecidableEq G] in
theorem rep_one (x : V) : ρ 1 x = x := by
  apply (ρ 1).injective
  rw [← hρ, one_mul]

theorem mean_power (μ : G → ℝ) (m : ℕ) :
    meanOp ρ (power μ m) = (meanOp ρ μ) ^ m := by
  induction m with
  | zero =>
    ext x
    simp [power, mean_apply, oneLaw, rep_one ρ hρ]
  | succ m ih =>
    ext x
    rw [power, mean_mix ρ hρ, ih, pow_succ']
    rfl

theorem mean_uniform_sym (hs : ∀ u ∈ W, u⁻¹ ∈ W) :
    Sym (meanOp ρ (uniform W)) := by
  intro x y
  rw [mean_apply, mean_apply, sum_inner, inner_sum]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun u => ⟪x, uniform W u • ρ u y⟫_ℝ)]
  refine sum_congr rfl fun u _ => ?_
  change ⟪uniform W u • ρ u x, y⟫_ℝ = ⟪x, uniform W u⁻¹ • ρ u⁻¹ y⟫_ℝ
  have he : u⁻¹ ∈ W ↔ u ∈ W :=
    ⟨fun h => by simpa using hs (u⁻¹) h, hs u⟩
  rw [real_inner_smul_left, real_inner_smul_right,
    ← (ρ u).inner_map_map x (ρ u⁻¹ y), ← hρ, mul_inv_cancel, rep_one ρ hρ]
  simp only [uniform, he]

theorem mean_product (W : Finset G) (μ : G → ℝ) (m : ℕ) :
    meanOp ρ (mix (uniform W) (power (gram μ) m)) =
      meanOp ρ (uniform W) * meanOp ρ (gram μ) ^ m := by
  ext x
  rw [mean_mix ρ hρ, mean_power ρ hρ]
  rfl

theorem step_displacement {μ : G → ℝ} (hμ : IsLaw μ) {z : V} {b : ℝ}
    (ht : StepBound (meanOp ρ μ) z b) (m : ℕ) :
    ∑ g, power μ m g * ‖ρ g z - z‖ ^ 2 ≤ m * b := by
  have hh := (mean_walk ρ (power_law hμ m)).displacement z
  rw [mean_power ρ hρ] at hh
  exact hh.trans_le ((pass_iff_step.mpr ht).pow m).displacement

omit [Group G] hρ in
theorem retained_lower (hμ : IsLaw μ) {z : V} {s k : ℝ}
    (hs : 0 < s) (hk : 100 ≤ k) (hc : ∑ g, μ g * ‖ρ g z - z‖ ^ 2 ≤ s ^ 2) :
    let E := ball (fun g => ‖ρ g z - z‖) (s * k)
    1 - 1 / k ^ 2 ≤ retained E μ ∧ 0.9999 ≤ retained E μ := by
  let E := ball (fun g => ‖ρ g z - z‖) (s * k)
  have hk0 : 0 < k := by linarith
  have h := retained_bound (E := E) hμ (fun g => ‖ρ g z - z‖) (s * k) (by positivity)
    (fun g hg => mem_filter.mpr ⟨mem_univ g, hg⟩)
  have hp : 1 - 1 / k ^ 2 ≤ retained E μ := by
    apply sub_le_comm.mpr
    apply (le_div_iff₀ (by positivity : 0 < k ^ 2)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : 0 < s ^ 2)
    calc
      _ = (1 - retained E μ) * (s * k) ^ 2 := by ring
      _ ≤ s ^ 2 := h.trans hc
      _ = _ := (one_mul _).symm
  refine ⟨hp, le_trans ?_ hp⟩
  rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < k ^ 2)]
  nlinarith only [hk]

/-- Conditioned input to the next Gram walk. -/
def nextLaw (z : V) (W : Finset G) (μ : G → ℝ) (i j : Fin 4) (s k : ℝ) : G → ℝ :=
  condition (ball (fun g => ‖ρ g z - z‖) (scale i j * s / Real.sqrt (d j) * k))
    (mix (uniform W) (power (gram μ) (copies i j)))

/-- The previous input is μ, so X_b is gram μ. The size parameter T is t_j log n,
k is n^0.001 and η is the strict trace margin at the end of the preceding block. -/
theorem next_law (X : Type*) [Fintype X] [DecidableEq X] [MulAction G X]
    (hij : i ≤ j) (hμ : IsLaw μ) (hw : W.Nonempty) (hsym : ∀ u ∈ W, u⁻¹ ∈ W)
    {z : V} {s k T η : ℝ} (hs : 0 < s) (hk : 100 ≤ k) (hT : 2 ≤ T)
    (hvol : Real.exp ((nu j + 0.0001) * T) ≤ W.card)
    (hball : ∀ u ∈ W, ‖ρ u z - z‖ ^ 2 ≤ (scale i j * s) ^ 2 / (D j ^ 2 * d j))
    (ht : StepBound (meanOp ρ (gram μ)) z (s ^ 2 / d i))
    (htrace : fixedTrace X (power (gram μ) (M i)) ≤ 3/2 - η)
    (hη : 384 / k ^ 2 ≤ η) :
    let Z := nextLaw ρ z W μ i j s k
    let Y := power (gram Z) (d j)
    IsLaw Z ∧ IsLaw Y ∧
    fixedTrace X Y ≤ 3/2 ∧ gram Z 1 ≤ Real.exp (-(nu j * T)) ∧
    StepBound (meanOp ρ (gram Z)) z ((scale i j * s) ^ 2 / d j) ∧
    ∑ g, Y g * ‖ρ g z - z‖ ^ 2 ≤ (scale i j * s) ^ 2 := by
  let r := scale i j * s / Real.sqrt (d j)
  let E := ball (fun g => ‖ρ g z - z‖) (r * k)
  let Q := mix (uniform W) (power (gram μ) (copies i j))
  let Z := condition E Q
  have hd : 0 < (d j : ℝ) := by exact_mod_cast d_pos j
  have hS := scale_pos i j
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = (scale i j * s) ^ 2 / d j := by
    unfold r
    rw [div_pow, Real.sq_sqrt hd.le]
  have hu := uniform_law hw
  have hm := power_law (gram_law hμ) (copies i j)
  have hq : IsLaw Q := mix_law hu hm
  have hwalk := mean_walk ρ hq
  have hop : meanOp ρ Q =
      meanOp ρ (uniform W) * meanOp ρ (gram μ) ^ copies i j :=
    mean_product ρ hρ W μ _
  rw [hop] at hwalk
  have hball' (u : G) (h : uniform W u ≠ 0) :
      ‖(ρ u).toLinearMap z - z‖ ^ 2 ≤ (scale i j * s) ^ 2 / (D j ^ 2 * d j) := by
    apply hball
    by_contra hn
    exact h (by simp [uniform, hn])
  have hquad := pass_iff_step.mpr ht
  have hU := mean_uniform_sym ρ hρ hsym
  have hcost : ∑ g, Q g * ‖ρ g z - z‖ ^ 2 ≤ r ^ 2 := by
    rw [hr2]
    exact next_displacement hij hs hquad (mean_walk ρ (gram_law hμ)).gap_nonneg
      hU (mean_walk ρ hu) hball' hwalk
  obtain ⟨hp1, hp2⟩ := retained_lower ρ hq hr hk hcost
  have hp : 0 < retained E Q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.9999) hp2
  have hz : IsLaw Z := condition_law hq hp
  have ht' : StepBound (meanOp ρ (gram Z)) z ((scale i j * s) ^ 2 / d j) :=
    pass_iff_step.mp (next_quadratic hij hs hquad (gram_symmetric ρ hρ μ) hU
      (mean_walk ρ hu) hball' hwalk (mean_walk ρ hz) (gram_inner ρ hρ Z) hp2
      (condition_dom hq hp))
  have hη' : 384 * (1 - retained E Q) ≤ η := by
    change 1 - 1 / k ^ 2 ≤ retained E Q at hp1
    rw [show 384 / k ^ 2 = 384 * (1 / k ^ 2) by ring] at hη
    linarith only [hp1, hη]
  refine ⟨hz, power_law (gram_law hz) _, fixedTrace_next X hij hu hμ htrace hp hη',
    atom_next j hm hw hT hvol hp2, ht', ?_⟩
  exact (step_displacement ρ hρ (gram_law hz) ht' (d j)).trans_eq (mul_div_cancel₀ _ hd.ne')

omit hρ

section Length
variable {ℓ : G → ℝ} {a b : ℝ} {ν : G → ℝ} {z : V} {s k : ℝ}

/-- An upper bound for every word of nonzero mass. -/
def LengthBound (ℓ μ : G → ℝ) (b : ℝ) : Prop := ∀ g, μ g ≠ 0 → ℓ g ≤ b

omit [Fintype G] [Group G] [DecidableEq G] in
theorem LengthBound.mono (h : LengthBound ℓ μ a) (hab : a ≤ b) :
    LengthBound ℓ μ b := fun g hg => (h g hg).trans hab

omit [DecidableEq G] in
theorem LengthBound.mix (hμ : LengthBound ℓ μ a) (hν : LengthBound ℓ ν b)
    (hsub : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) : LengthBound ℓ (mix μ ν) (a + b) := by
  intro g hg
  by_contra hn
  apply hg
  apply sum_eq_zero
  intro u _
  by_cases hu : μ u = 0
  · rw [hu, zero_mul]
  by_cases hv : ν (u⁻¹ * g) = 0
  · rw [hv, mul_zero]
  have h := hsub u (u⁻¹ * g)
  rw [mul_inv_cancel_left] at h
  exact False.elim (hn (h.trans (add_le_add (hμ _ hu) (hν _ hv))))

theorem LengthBound.power (hμ : LengthBound ℓ μ a) (hone : ℓ 1 = 0)
    (hsub : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y) (m : ℕ) :
    LengthBound ℓ (power μ m) (m * a) := by
  induction m with
  | zero =>
    intro g hg
    by_cases h : g = 1
    · simp [h, hone]
    exact False.elim (hg (by simp [WalkOrbit.power, oneLaw, h]))
  | succ m ih =>
    rw [WalkOrbit.power, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact hμ.mix ih hsub

theorem LengthBound.condition_gram {E : Finset G} (hμ : LengthBound ℓ μ a)
    (hinv : ∀ x y, ℓ (x⁻¹ * y) ≤ ℓ x + ℓ y) :
    LengthBound ℓ (gram (condition E μ)) (2 * a) :=
  fun _ hg => gram_condition_support hinv (fun x _ hx => hμ x hx) hg

/-- Ordinary length of X_j and Y_j. -/
theorem next_length (hij : i ≤ j) (hs : 0 < s) {R : ℝ} (hR : 0 ≤ R)
    (hone : ℓ 1 = 0) (hsub : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hinv : ∀ x y, ℓ (x⁻¹ * y) ≤ ℓ x + ℓ y)
    (hprev : LengthBound ℓ (gram μ) (R * (s ^ 2 / d i)))
    (hW : ∀ u ∈ W, ℓ u ≤ R * ((scale i j * s) ^ 2 / (D j ^ 2 * d j))) :
    let Z := nextLaw ρ z W μ i j s k
    LengthBound ℓ (gram Z) (R * ((scale i j * s) ^ 2 / d j)) ∧
    LengthBound ℓ (power (gram Z) (d j)) (R * (scale i j * s) ^ 2) := by
  have hw : LengthBound ℓ (uniform W) (R * ((scale i j * s) ^ 2 / (D j ^ 2 * d j))) := by
    intro u hu
    apply hW
    by_contra hn
    exact hu (by simp [uniform, hn])
  have hz : LengthBound ℓ (gram (nextLaw ρ z W μ i j s k)) (R * ((scale i j * s) ^ 2 / d j)) := by
    refine ((hw.mix (hprev.power hone hsub (copies i j)) hsub).condition_gram hinv).mono ?_
    exact ordinary_length hij hs hR le_rfl (by linarith only)
  have hd : 0 < (d j : ℝ) := by exact_mod_cast d_pos j
  refine ⟨hz, (hz.power hone hsub (d j)).mono ?_⟩
  exact le_of_eq (by field_simp)

/-- All powers through M_j lie inside the next fixed-letter test. -/
theorem next_support (hs : 0 < s) (hk : 262144 ≤ k)
    (hone : ℓ 1 = 0) (hsub : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hinv : ∀ x y, ℓ (x⁻¹ * y) ≤ ℓ x + ℓ y)
    (hl : ∀ g, ℓ g = ‖ρ g z - z‖) {m : ℕ} (hm : m ≤ M j) :
    LengthBound ℓ (power (gram (nextLaw ρ z W μ i j s k)) m) (scale i j * s * k ^ 2) := by
  let r := scale i j * s / Real.sqrt (d j) * k
  have hx : LengthBound ℓ (gram (nextLaw ρ z W μ i j s k)) (2 * r) := by
    intro g hg
    apply gram_condition_support hinv _ hg
    intro x hx _
    rw [hl]
    exact (mem_filter.mp hx).2
  have hk' : 0 < k := by linarith only [hk]
  have hS := scale_pos i j
  have hr : 0 ≤ r := by unfold r; positivity
  refine (hx.power hone hsub m).mono ?_
  calc
    _ ≤ (M j : ℝ) * (2 * r) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hm) (by positivity)
    _ = 2 * (M j : ℝ) * (scale i j * s * k / Real.sqrt (d j)) := by unfold r; ring
    _ ≤ _ := support_radius j (mul_pos hS hs).le hk

end Length

end

end Six.BlockNext
