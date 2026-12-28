import Six.BlockTrace
import Six.WalkOrbit

/-! Action matrices, trace and conditioning for the actual finite laws of
paper.tex 2785–2803. The action may in particular be on injective tuples. -/

namespace Six.BlockNext
open Matrix Finset Six.WalkCondition Six.WalkOrbit Six.WalkKernel
open scoped Matrix
noncomputable section

variable {G : Type*} [Fintype G] [Group G]
variable (X : Type*) [Fintype X] [DecidableEq X] [MulAction G X]
variable {μ w : G → ℝ}

/-- Matrix acting on distributions as column vectors. -/
def act (μ : G → ℝ) : Matrix X X ℝ := Matrix.of (fun y x => WalkCondition.row μ x y)

theorem trace_act (μ : G → ℝ) : (act X μ).trace = fixedTrace X μ := by
  simp only [Matrix.trace, Matrix.diag_apply, act, Matrix.of_apply, WalkCondition.row, fixedTrace, mul_sum]
  rw [sum_comm]

theorem act_mix (w μ : G → ℝ) : act X (mix w μ) = act X w * act X μ := by
  ext i j
  simp only [Matrix.mul_apply, act, Matrix.of_apply, WalkKernel.row_mix]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Fintype X] in
theorem act_reverse (μ : G → ℝ) :
    act X (fun g => μ g⁻¹) = (act X μ)ᴴ := by
  ext i j
  simp only [act, Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial, WalkCondition.row]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => μ g⁻¹ * if g • j = i then 1 else 0)]
  refine sum_congr rfl (fun g _ => ?_)
  change μ g⁻¹⁻¹ * (if g⁻¹ • j = i then 1 else 0) = _
  simp only [inv_inv, show g⁻¹ • j = i ↔ g • i = j by rw [inv_smul_eq_iff, eq_comm]]

theorem act_gram (μ : G → ℝ) : act X (gram μ) = (act X μ)ᴴ * act X μ := by
  have heq : gram μ = mix (fun g => μ g⁻¹) μ := by
    funext g
    unfold gram mix
    exact (Equiv.sum_comp (Equiv.inv G) (fun u => μ u * μ (u * g))).symm
  rw [heq, act_mix, act_reverse]

theorem act_vec (μ : G → ℝ) (v : X → ℝ) (i : X) :
    (act X μ *ᵥ v) i = ∑ u, μ u * v (u⁻¹ • i) := by
  simp only [Matrix.mulVec, dotProduct, act, Matrix.of_apply, WalkCondition.row, sum_mul]
  rw [sum_comm]
  simp [smul_eq_iff_eq_inv_smul]

theorem act_contraction (hμ : IsLaw μ) :
    (1 - (act X μ)ᴴ * act X μ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub (isHermitian_conjTranspose_mul_self _)) (fun v => ?_)
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
    dotProduct_mulVec, ← star_mulVec, sub_nonneg]
  simp only [dotProduct, Pi.star_apply, star_trivial, act_vec, ← pow_two]
  calc
    _ ≤ ∑ i : X, ∑ u, μ u * v (u⁻¹ • i) ^ 2 := by
      apply sum_le_sum
      intro i _
      let a := ∑ u, μ u * v (u⁻¹ • i)
      have hx : ∑ u, (μ u * v (u⁻¹ • i) * (2 * a) - μ u * a ^ 2) ≤
          ∑ u, μ u * v (u⁻¹ • i) ^ 2 := by
        refine sum_le_sum (fun u _ => ?_)
        linarith only [mul_nonneg (hμ.1 u) (sq_nonneg (v (u⁻¹ • i) - a))]
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hμ.2] at hx
      change a * (2 * a) - 1 * a ^ 2 ≤ _ at hx
      change a ^ 2 ≤ _
      linarith only [hx]
    _ = _ := by
      rw [sum_comm]
      have he (u : G) : ∑ i, v (u⁻¹ • i) ^ 2 = ∑ i, v i ^ 2 :=
        Equiv.sum_comp (MulAction.toPerm u⁻¹) (fun i => v i ^ 2)
      simp_rw [← mul_sum, he]
      rw [← sum_mul, hμ.2, one_mul]

variable [DecidableEq G]

theorem act_power (μ : G → ℝ) (m : ℕ) : act X (power μ m) = (act X μ) ^ m := by
  induction m with
  | zero =>
    ext i j
    simp [power, act, row_one, Matrix.one_apply, eq_comm]
  | succ m ih => rw [power, act_mix, ih, pow_succ']

/-- An elementwise domination at one step propagates through all products. -/
theorem power_dom {v : G → ℝ} {r : ℝ} (hv : IsLaw v) (hμ : IsLaw μ)
    (hr : 0 ≤ r) (hdom : ∀ g, r * v g ≤ μ g) (m : ℕ) (g : G) :
    r ^ m * power v m g ≤ power μ m g := by
  induction m generalizing g with
  | zero => simp [power]
  | succ m ih =>
    rw [power, power, pow_succ', mix, mix, mul_sum]
    apply sum_le_sum
    intro u _
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hdom u) (ih _)
      (mul_nonneg (pow_nonneg hr _) ((power_law hv m).1 _)) (hμ.1 _)

/-- Domination after conditioning the generating law of a Gram walk. -/
theorem trace_power_condition {E : Finset G} (hμ : IsLaw μ)
    (hp : 0 < retained E μ) (m : ℕ) :
    retained E μ ^ (2 * m) * fixedTrace X (power (gram (condition E μ)) m) ≤
      fixedTrace X (power (gram μ) m) := by
  rw [pow_mul, fixedTrace, fixedTrace, mul_sum]
  apply sum_le_sum
  intro g _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (power_dom (gram_law (condition_law hμ hp)) (gram_law hμ) (sq_nonneg _)
      (gram_condition_dom hμ hp) m g) (sum_nonneg fun _ _ => by split <;> norm_num)

/-- The nonlinear comparison for a finite group action, with the cost
of a uniform step on the left. -/
theorem fixedTrace_before {i j : Fin 4} (hij : i ≤ j)
    (hw : IsLaw w) (μ : G → ℝ) :
    let Z := mix w (power (gram μ) (copies i j))
    fixedTrace X (power (gram Z) (d j)) ≤ fixedTrace X (power (gram μ) (M i)) := by
  dsimp only
  rw [← trace_act, ← trace_act, act_power, act_power, act_gram, act_mix, act_power]
  have hg : (act X (gram μ)).IsHermitian := by
    rw [act_gram]
    exact isHermitian_conjTranspose_mul_self _
  exact trace_before_conditioning hij hg (act_contraction X hw)

/-- The trace requirement propagates from the preceding block with any
fixed positive margin η, as soon as the discarded mass is at most η/384. -/
theorem fixedTrace_next {i j : Fin 4} (hij : i ≤ j)
    (hw : IsLaw w) (hμ : IsLaw μ) {E : Finset G} {η : ℝ}
    (htrace : fixedTrace X (power (gram μ) (M i)) ≤ 3/2 - η)
    (hp : 0 < retained E (mix w (power (gram μ) (copies i j))))
    (hη : 384 * (1 - retained E (mix w (power (gram μ) (copies i j)))) ≤ η) :
    let Z := mix w (power (gram μ) (copies i j))
    fixedTrace X (power (gram (condition E Z)) (d j)) ≤ 3/2 := by
  let Z := mix w (power (gram μ) (copies i j))
  have hz : IsLaw Z := mix_law hw (power_law (gram_law hμ) _)
  have hp1 : retained E Z ≤ 1 := by
    unfold retained
    refine le_trans ?_ hz.2.le
    apply sum_le_sum
    intro g _
    split
    · exact le_rfl
    · exact hz.1 g
  exact conditioned_trace j hp hp1 hη
    ((trace_power_condition X hz hp _).trans ((fixedTrace_before X hij hw μ).trans htrace))

theorem atom_next {E W : Finset G} (j : Fin 4) (hμ : IsLaw μ) (hw : W.Nonempty)
    {T : ℝ} (hT : 2 ≤ T) (hvol : Real.exp ((nu j + 0.0001) * T) ≤ W.card)
    (hp : 0.9999 ≤ retained E (mix (uniform W) μ)) :
    gram (condition E (mix (uniform W) μ)) 1 ≤ Real.exp (-(nu j * T)) := by
  have hz := mix_law (uniform_law hw) hμ
  have hp0 : 0 < retained E (mix (uniform W) μ) := by linarith only [hp]
  have hc := condition_law hz hp0
  simp only [gram, mul_one, ← pow_two]
  refine conditioned_atom j hp hT (le_refl _) _ hc.1 hc.2 (fun x =>
    (condition_dom hz hp0 x).trans ((mix_cap hμ (uniform_cap W) x).trans ?_))
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) hvol

end

end Six.BlockNext
