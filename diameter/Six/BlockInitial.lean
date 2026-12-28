import Six.BlockTransfer

/-! Initial block from either starting law in paper.tex 2694–2702,
2788–2803 and 3238–3241. -/
namespace Six.BlockNext
open Finset Matrix Six.WalkCondition Six.WalkOrbit Six.WalkPotential
open scoped InnerProductSpace Matrix
noncomputable section

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {μ : G → ℝ} {W : Finset G} {j : Fin 4}

theorem gram_trace_dyadic_le (X : Type*) [Fintype X] [DecidableEq X] [MulAction G X]
    (hμ : IsLaw μ) (m : ℕ) :
    fixedTrace X (power (gram μ) (2 ^ m)) ≤ fixedTrace X (gram μ) := by
  rw [← trace_act, ← trace_act, act_power, act_gram]
  let A := act X μ
  have hg : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self _
  have ht : IsLaw (fun g => μ g⁻¹) :=
    ⟨fun g => hμ.1 _, (Equiv.sum_comp (Equiv.inv G) μ).trans hμ.2⟩
  have hc := act_contraction X ht
  rw [act_reverse, conjTranspose_conjTranspose] at hc
  have hdiff : (Aᴴ * A - (Aᴴ * A) ^ 2).PosSemidef := by
    have hu := hc.conjTranspose_mul_mul_same A
    simpa only [A, mul_sub, sub_mul, Matrix.mul_one, pow_two, Matrix.mul_assoc] using hu
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_mul]
    exact (trace_pow_two_mono (hg.pow 2) hg hdiff m).trans ih

theorem budget_from_displacement {A : Module.End ℝ V} (hc : ∀ x, 0 ≤ gap A x)
    {z : V} {b : ℝ} (hz : 2 * (‖z‖ ^ 2 - ⟪A z, z⟫_ℝ) ≤ 0.16 * b)
    (hb : 0 ≤ b) : Budget A z (0.999 * b) := by
  intro y
  have h₁ : gap A (z + y) + gap A (z - y) = 2 * (gap A z + gap A y) := by
    simp only [gap, map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
    ring
  have h₂ : gap A y ≤ ‖y‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  have h₃ : gap A z ≤ 2 * (‖z‖ ^ 2 - ⟪A z, z⟫_ℝ) := by
    unfold gap
    linarith only [sq_nonneg ‖A z - z‖, norm_sub_sq_real (A z) z]
  linarith only [h₁, h₂, h₃, hz, hb, hc (z - y)]

variable (ρ : G → V →ₗᵢ[ℝ] V) (hρ : ∀ (g h : G) (x : V), ρ (g * h) x = ρ g (ρ h x))

def initialLaw (z : V) (W : Finset G) (μ : G → ℝ) (j : Fin 4) (s k : ℝ) : G → ℝ :=
  condition (ball (fun g => ‖ρ g z - z‖) (s / Real.sqrt (d j) * k)) (mix (uniform W) μ)

include hρ in
theorem initial_cost (hμ : IsLaw μ) (hw : W.Nonempty) (hsym : ∀ u ∈ W, u⁻¹ ∈ W)
    {z : V} {s : ℝ}
    (hball : ∀ u ∈ W, ‖ρ u z - z‖ ^ 2 ≤ s ^ 2 / (D j ^ 2 * d j))
    (hc : ∑ g, μ g * ‖ρ g z - z‖ ^ 2 ≤ 0.04 * (s ^ 2 / d j)) :
    let Q := mix (uniform W) μ
    ∑ g, Q g * ‖ρ g z - z‖ ^ 2 ≤ 0.16 * (s ^ 2 / d j) := by
  have hU := mean_uniform_sym ρ hρ hsym
  have h₁ := mean_walk ρ (uniform_law hw)
  have h₂ := mean_walk ρ hμ
  have hm := mean_walk ρ (mix_law (uniform_law hw) hμ)
  have hu : 2 * (‖z‖ ^ 2 - ⟪meanOp ρ (uniform W) z, z⟫_ℝ) ≤ 0.04 * (s ^ 2 / d j) := by
    apply h₁.displacement_le
    intro u h
    have hmem : u ∈ W := by
      by_contra hn
      exact h (by simp [uniform, hn])
    have hd : 1 / D j ^ 2 ≤ 0.04 := by fin_cases j <;> norm_num [D]
    refine (hball u hmem).trans ?_
    convert mul_le_mul_of_nonneg_right hd (show 0 ≤ s ^ 2 / d j by positivity) using 1
    ring
  have hprod := hU.product_displacement (h₁.gap_nonneg z) (h₂.gap_nonneg z)
  have hop : meanOp ρ (mix (uniform W) μ) = meanOp ρ (uniform W) * meanOp ρ μ := by
    ext x
    exact mean_mix ρ hρ _ _ x
  have hq := hm.displacement z
  rw [hop] at hq
  have hstart := (h₂.displacement z).symm.trans_le hc
  refine hq.trans_le ?_
  linarith only [hprod, hu, hstart]

include hρ in
/-- A start with squared trace at most 5/4 and sufficiently small displacement
satisfies the same conclusions as a subsequent block. -/
theorem initial_law (X : Type*) [Fintype X] [DecidableEq X] [MulAction G X]
    (hμ : IsLaw μ) (hw : W.Nonempty) (hsym : ∀ u ∈ W, u⁻¹ ∈ W)
    {z : V} {s k T : ℝ} (hs : 0 < s) (hk : 100 ≤ k) (hT : 2 ≤ T)
    (hvol : Real.exp ((nu j + 0.0001) * T) ≤ W.card)
    (hball : ∀ u ∈ W, ‖ρ u z - z‖ ^ 2 ≤ s ^ 2 / (D j ^ 2 * d j))
    (hc : ∑ g, μ g * ‖ρ g z - z‖ ^ 2 ≤ 0.04 * (s ^ 2 / d j))
    (htrace : fixedTrace X (gram μ) ≤ 5/4) :
    let Z := initialLaw ρ z W μ j s k
    let Y := power (gram Z) (d j)
    IsLaw Z ∧ IsLaw Y ∧
    fixedTrace X Y ≤ 3/2 ∧ gram Z 1 ≤ Real.exp (-(nu j * T)) ∧
    StepBound (meanOp ρ (gram Z)) z (s ^ 2 / d j) ∧
    ∑ g, Y g * ‖ρ g z - z‖ ^ 2 ≤ s ^ 2 := by
  let r := s / Real.sqrt (d j)
  let E := ball (fun g => ‖ρ g z - z‖) (r * k)
  let Q := mix (uniform W) μ
  let Z := condition E Q
  have hd : 0 < (d j : ℝ) := by exact_mod_cast d_pos j
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = s ^ 2 / d j := by
    unfold r
    rw [div_pow, Real.sq_sqrt hd.le]
  have hu := uniform_law hw
  have hq : IsLaw Q := mix_law hu hμ
  have hwalk := mean_walk ρ hq
  have hcost : ∑ g, Q g * ‖ρ g z - z‖ ^ 2 ≤ 0.16 * (s ^ 2 / d j) :=
    initial_cost ρ hρ hμ hw hsym hball hc
  have hcost' : ∑ g, Q g * ‖ρ g z - z‖ ^ 2 ≤ r ^ 2 := by
    linarith only [hcost, hr2, sq_nonneg r]
  have hp2 : 0.9999 ≤ retained E Q := (retained_lower ρ hq hr hk hcost').2
  have hp : 0 < retained E Q := by linarith only [hp2]
  have hz : IsLaw Z := condition_law hq hp
  have hz' := mean_walk ρ hz
  have hb := budget_from_displacement hwalk.gap_nonneg
    ((hwalk.displacement z).symm.trans_le hcost) (by positivity)
  have ht' : StepBound (meanOp ρ (gram Z)) z (s ^ 2 / d j) :=
    pass_iff_step.mp ((hb.condition (by positivity) hwalk hz' hp2
      (condition_dom hq hp)).pass (gram_inner ρ hρ Z) hz'.gap_nonneg)
  have ht : fixedTrace X (gram Z) ≤ 3 / 2 := by
    have he := (trace_gram_condition X hq hp).trans
      ((trace_gram_mix X hu μ).trans htrace)
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    linarith only [he, pow_le_pow_left₀ (by norm_num) hp2 2]
  refine ⟨hz, power_law (gram_law hz) _, ?_,
    atom_next j hμ hw hT hvol hp2, ht', ?_⟩
  · rw [d_eq_two_pow j]
    exact (gram_trace_dyadic_le X hz _).trans ht
  · exact (step_displacement ρ hρ (gram_law hz) ht' (d j)).trans_eq (mul_div_cancel₀ _ hd.ne')

section Length
variable {ℓ : G → ℝ} {z : V} {s k : ℝ}

/-- Ordinary length at the initial block, assuming the earlier walk
uses at most a quarter of the initial squared radius allowance. -/
theorem initial_length {R : ℝ} (hR : 0 ≤ R)
    (hone : ℓ 1 = 0) (hsub : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hinv : ∀ x y, ℓ (x⁻¹ * y) ≤ ℓ x + ℓ y)
    (hprev : LengthBound ℓ μ (R * (s ^ 2 / d j) / 4))
    (hW : ∀ u ∈ W, ℓ u ≤ R * (s ^ 2 / (D j ^ 2 * d j))) :
    let Z := initialLaw ρ z W μ j s k
    LengthBound ℓ (gram Z) (R * (s ^ 2 / d j)) ∧
    LengthBound ℓ (power (gram Z) (d j)) (R * s ^ 2) := by
  have hw : LengthBound ℓ (uniform W) (R * (s ^ 2 / (D j ^ 2 * d j))) := by
    intro u hu
    apply hW
    by_contra hn
    exact hu (by simp [uniform, hn])
  have hz : LengthBound ℓ (gram (initialLaw ρ z W μ j s k)) (R * (s ^ 2 / d j)) := by
    refine ((hw.mix hprev hsub).condition_gram hinv).mono ?_
    have hD : 1 / D j ^ 2 ≤ 1 / 4 := by fin_cases j <;> norm_num [D]
    have hh := mul_le_mul_of_nonneg_right hD (show 0 ≤ R * (s ^ 2 / d j) by positivity)
    rw [show R * (s ^ 2 / (D j ^ 2 * d j)) = 1 / D j ^ 2 * (R * (s ^ 2 / d j)) by ring]
    linarith only [hh]
  have hd : 0 < (d j : ℝ) := by exact_mod_cast d_pos j
  refine ⟨hz, (hz.power hone hsub (d j)).mono ?_⟩
  exact le_of_eq (by field_simp)

/-- All tested powers of the initial walk lie inside its test radius. -/
theorem initial_support (hs : 0 < s) (hk : 262144 ≤ k)
    (hone : ℓ 1 = 0) (hsub : ∀ x y, ℓ (x * y) ≤ ℓ x + ℓ y)
    (hinv : ∀ x y, ℓ (x⁻¹ * y) ≤ ℓ x + ℓ y)
    (hl : ∀ g, ℓ g = ‖ρ g z - z‖) {m : ℕ} (hm : m ≤ M j) :
    LengthBound ℓ (power (gram (initialLaw ρ z W μ j s k)) m) (s * k ^ 2) := by
  let r := s / Real.sqrt (d j) * k
  have hx : LengthBound ℓ (gram (initialLaw ρ z W μ j s k)) (2 * r) := by
    intro g hg
    apply gram_condition_support hinv _ hg
    intro x hx _
    rw [hl]
    exact (mem_filter.mp hx).2
  have hk' : 0 < k := by linarith only [hk]
  have hr : 0 ≤ r := by unfold r; positivity
  refine (hx.power hone hsub m).mono ?_
  calc
    _ ≤ (M j : ℝ) * (2 * r) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hm) (by positivity)
    _ = 2 * (M j : ℝ) * (s * k / Real.sqrt (d j)) := by unfold r; ring
    _ ≤ _ := support_radius j hs.le hk

end Length

end

end Six.BlockNext
