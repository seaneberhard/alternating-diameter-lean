import Mathlib.MeasureTheory.Measure.Real
import Radius.Packing

/-! A finite dimensional Haar-volume substitute for the Gaussian small-ball step. -/

noncomputable section
open MeasureTheory Module Real Metric
open scoped RealInnerProductSpace BigOperators
namespace Babai
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Radius comparing a second ball to the base ball of radius √dim. -/
def radius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ℝ) :=
  √(finrank ℝ E : ℝ) * exp (a / (finrank ℝ E : ℝ))

variable [Nontrivial E]

lemma dim_pos : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℝ E)
lemma radius_pos (a : ℝ) : 0 < radius E a :=
  mul_pos (sqrt_pos.2 dim_pos) (exp_pos _)

lemma radius_sq (a : ℝ) : (finrank ℝ E : ℝ) + 2 * a ≤ (radius E a) ^ 2 := by
  have hd : 0 < (finrank ℝ E : ℝ) := dim_pos
  rw [radius, mul_pow, sq_sqrt hd.le, sq (exp _), ← exp_add]
  refine le_trans (b := (finrank ℝ E : ℝ) * (a / (finrank ℝ E : ℝ) + a / (finrank ℝ E : ℝ) + 1))
    ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hd.le)
  apply le_of_eq
  field_simp
  ring

abbrev base (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ball (0 : E) (√(finrank ℝ E : ℝ))

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [BorelSpace E] in
lemma vol_base_pos : 0 < μ.real (base E) :=
  ENNReal.toReal_pos (measure_ball_pos μ 0 (sqrt_pos.2 dim_pos)).ne' measure_ball_lt_top.ne

lemma vol_radius (x : E) (a : ℝ) :
    μ.real (ball x (radius E a)) = exp a * μ.real (base E) := by
  have hd : 0 < (finrank ℝ E : ℝ) := dim_pos
  rw [measureReal_def, μ.addHaar_ball_of_pos x (radius_pos a),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (radius_pos a).le _),
    base, measureReal_def, μ.addHaar_ball_of_pos 0 (sqrt_pos.2 hd),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), radius,
    mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ hd.ne']
  ring

/-- A cap of height parameter t has relative volume at most exp(-t²/2). -/
theorem cap_vol (w : E) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (base E ∩ {z : E | t * ‖w‖ < ⟪z, w⟫}) ≤
      exp (-(t^2) / 2) * μ.real (base E) := by
  by_cases hw : w = 0
  · simp only [hw, inner_zero_right, norm_zero, mul_zero, lt_self_iff_false, Set.ofPred_false,
      Set.inter_empty, measureReal_empty]
    exact mul_nonneg (exp_pos _).le measureReal_nonneg
  have hp := norm_pos_iff.mpr hw
  let c : E := (t / ‖w‖) • w
  have hc : ‖c‖ = t := by
    rw [show c = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ht hp.le),
      div_mul_cancel₀ _ hp.ne']
  rw [← vol_radius μ c]
  refine measureReal_mono ?_
  intro z hz
  have ha : ‖z‖ < √(finrank ℝ E : ℝ) := by simpa [base] using hz.1
  have hb : t * ‖w‖ < ⟪z, w⟫ := hz.2
  have hd : ‖z‖ ^ 2 < (finrank ℝ E : ℝ) := (lt_sqrt (norm_nonneg z)).mp ha
  have he : t ^ 2 ≤ ⟪z, c⟫ := by
    rw [show c = _ from rfl, real_inner_smul_right]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.le (div_nonneg ht hp.le))
    apply le_of_eq
    field_simp
  rw [mem_ball, dist_eq_norm]
  have hf := radius_sq (E := E) (-(t^2) / 2)
  have hg : ‖z - c‖ ^ 2 < (radius E (-(t^2) / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hc]
    linarith
  by_contra! h
  exact hg.not_ge (pow_le_pow_left₀ (radius_pos _).le h _)

section Algebra
variable {ι : Type*} [Fintype ι]

/-- A diagonal stretching, in the given orthonormal basis. -/
def stretch (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) : E →ₗ[ℝ] E :=
  b.toBasis.constr ℝ (fun i => d i • b i)

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma stretch_basis (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) (i : ι) :
    stretch b d (b i) = d i • b i := by
  simpa only [stretch, b.coe_toBasis] using
    (b.toBasis.constr_basis ℝ (fun j => d j • b j) i)

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma stretch_coord (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) (i : ι) (x : E) :
    ⟪b i, stretch b d x⟫ = d i * ⟪b i, x⟫ := by
  classical
  conv_lhs => rw [← b.sum_repr x]
  simp [map_sum, map_smul, stretch_basis, inner_sum, real_inner_smul_right, b.inner_eq_ite,
    OrthonormalBasis.repr_apply_apply, mul_ite, mul_comm]

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma stretch_det (b : OrthonormalBasis ι ℝ E) (d : ι → ℝ) :
    LinearMap.det (stretch b d) = ∏ i, d i := by
  classical
  have hm : LinearMap.toMatrix b.toBasis b.toBasis (stretch b d) = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis,
      stretch_coord, b.inner_eq_ite, Matrix.diagonal_apply]
    simp [mul_ite]
  rw [← LinearMap.det_toMatrix b.toBasis, hm, Matrix.det_diagonal]

private lemma scalar_stretch (x y a : ℝ) (ha : 0 ≤ a) :
    (√(1+a) * x - a * y / √(1+a)) ^ 2 ≤ x ^ 2 + a * (x - y)^2 := by
  have hp : 0 < √(1+a) := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [← mul_pow, mul_sub, mul_div_cancel₀ _ hp.ne', ← mul_assoc, ← sq, sq_sqrt (by positivity)]
  nlinarith only [mul_nonneg ha (sq_nonneg y)]

/-- Preconditioning a translated ellipsoid costs a factor exp(1/2) in volume. -/
theorem ellipsoid_vol (b : OrthonormalBasis ι ℝ E) (c : E) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    μ.real (base E ∩ {z : E | (∑ i, a i * ⟪b i, z - c⟫ ^ 2) ≤ 1}) ≤
    (∏ i, √(1+a i))⁻¹ * (exp (1/2) * μ.real (base E)) := by
  let d (i : ι) := √(1+a i)
  let f := stretch b d
  let y := stretch b (fun i => a i / d i) c
  have hf : 0 < LinearMap.det f := by
    rw [show f = stretch b d from rfl, stretch_det]
    exact Finset.prod_pos fun i _ => sqrt_pos.mpr (by linarith [ha i])
  have hcont : base E ∩ {z : E | (∑ i, a i * ⟪b i, z - c⟫ ^ 2) ≤ 1} ⊆
      f ⁻¹' ball y (radius E (1/2)) := by
    intro z hz
    have hb : ‖z‖ ^ 2 < (finrank ℝ E : ℝ) := by
      rw [← lt_sqrt (norm_nonneg z)]
      simpa [base] using hz.1
    have hh : ‖f z - y‖ ^ 2 ≤ ‖z‖ ^ 2 + ∑ i, a i * ⟪b i, z - c⟫ ^ 2 := by
      rw [← b.sum_sq_inner_right, ← b.sum_sq_inner_right z, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro i _
      simp only [f, y, inner_sub_right, stretch_coord, d, div_mul_eq_mul_div]
      exact scalar_stretch _ _ _ (ha i)
    rw [Set.mem_preimage, mem_ball, dist_eq_norm]
    have hb' : ‖f z - y‖ ^ 2 < radius E (1/2) ^ 2 := by
      have hc : (∑ i, a i * ⟪b i, z - c⟫ ^ 2) ≤ 1 := hz.2
      linarith [radius_sq (E := E) (1/2)]
    by_contra! h
    exact hb'.not_ge (pow_le_pow_left₀ (radius_pos _).le h _)
  have hfin : μ (f ⁻¹' ball y (radius E (1/2))) ≠ ⊤ := by
    rw [μ.addHaar_preimage_linearMap hf.ne']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  refine (measureReal_mono hcont hfin).trans_eq ?_
  rw [measureReal_def, μ.addHaar_preimage_linearMap hf.ne', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hf), ← measureReal_def,
    vol_radius, show f = stretch b d from rfl, stretch_det]
end Algebra

section Cover
variable {ι I : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma union_vol {T : Finset I} {F : I → Set E} {v : ℝ}
    (h : ∀ i ∈ T, μ.real (base E ∩ F i) ≤ v) :
    μ.real (base E ∩ ⋃ i ∈ T, F i) ≤ (T.card : ℝ) * v := by
  simp_rw [Set.inter_iUnion]
  rw [← nsmul_eq_mul]
  exact (measureReal_biUnion_finset_le T (fun i => base E ∩ F i)).trans
    (Finset.sum_le_card_nsmul _ _ _ h)

private lemma abs_cap_vol (w : E) {t : ℝ} (ht : 0 ≤ t) :
    μ.real (base E ∩ {z : E | t * ‖w‖ < |⟪z, w⟫|}) ≤
      2 * (exp (-(t^2) / 2) * μ.real (base E)) := by
  have h : {z : E | t * ‖w‖ < |⟪z, w⟫|} =
      {z : E | t * ‖w‖ < ⟪z, w⟫} ∪ {z : E | t * ‖-w‖ < ⟪z, -w⟫} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, inner_neg_right, norm_neg, lt_abs]
  rw [h, Set.inter_union_distrib_left, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (cap_vol μ w ht) (cap_vol μ (-w) ht))

private lemma cap_factor {H : ℝ} (hH : 1 ≤ H) :
    exp (3*H) * (2 * exp (-((4 * H)^2) / 2)) ≤ 1/2 := by
  rw [mul_left_comm, ← exp_add]
  have h : 3*H + -((4 * H)^2) / 2 ≤ -4 := by nlinarith [sq_nonneg (H-1)]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp 4]

private lemma det_factor {H : ℝ} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hlarge : 2*H+3 < ∑ i, log (1+a i)) :
    exp H * ((∏ i, √(1+a i))⁻¹ * exp (1/2)) < 1/2 := by
  have hpos (i : ι) : 0 < √(1+a i) := sqrt_pos.mpr (by linarith [ha i])
  have hlog : log (∏ i, √(1+a i)) = (∑ i, log (1+a i)) / 2 := by
    rw [Real.log_prod (fun i _ => (hpos i).ne'), Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => log_sqrt (by linarith [ha i])
  have hp : 0 < ∏ i, √(1+a i) := Finset.prod_pos fun i _ => hpos i
  rw [← exp_log hp, hlog, ← exp_neg, ← exp_add, ← exp_add]
  refine lt_of_lt_of_le (exp_lt_exp.mpr (show H + (-((∑ i, log (1+a i)) / 2) + 1/2) < -1 by linarith)) ?_
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])

lemma partial_vol 
    {b : ι → E} (hb : Orthonormal ℝ b) (c : E) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    μ.real (base E ∩ {z : E | (∑ i, a i * ⟪b i, z - c⟫ ^ 2) ≤ 1}) ≤
    (∏ i, √(1+a i))⁻¹ * (exp (1/2) * μ.real (base E)) := by
  classical
  have h0 := (orthonormal_subtype_range hb.linearIndependent.injective).mpr hb
  obtain ⟨u,B,hu,hB⟩ := h0.exists_orthonormalBasis_extension
  let e : ι → u := fun i => ⟨b i,hu ⟨i,rfl⟩⟩
  have he : Function.Injective e :=
    fun _ _ h => hb.linearIndependent.injective (congrArg Subtype.val h)
  have hBe (i : ι) : B (e i) = b i := by rw [hB]
  let A : u → ℝ := Function.extend e a (fun _ => 0)
  have hA (i : ι) : A (e i) = a i := he.extend_apply a _ _
  have hz (j : u) (hj : j ∉ Set.range e) : A j = 0 := Function.extend_apply' a _ j hj
  have hpos (j : u) : 0 ≤ A j := by
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [hA]; exact ha i
    · rw [hz j hj]
  have hsum (z : E) : (∑ i, a i * ⟪b i, z - c⟫ ^ 2) = ∑ j, A j * ⟪B j,z-c⟫^2 :=
    Fintype.sum_of_injective e he _ _ (fun j hj => by rw [hz j hj,zero_mul])
      (fun i => by rw [hBe,hA])
  have hprod : (∏ i, √(1+a i)) = ∏ j, √(1+A j) :=
    Fintype.prod_of_injective e he _ _ (fun j hj => by rw [hz j hj,add_zero,Real.sqrt_one])
      (fun i => by rw [hA])
  simp_rw [hsum,hprod]
  exact ellipsoid_vol μ B c A hpos

omit [MeasurableSpace E] [BorelSpace E] in
/-- If every vector passing at most exp(3H) linear tests belongs to a union of
at most exp(H) translates and rotations of an ellipsoid, its log determinant
is at most 2H+3. There is no dependence on the dimension or translations. -/
theorem logdet_orthogonal (T : Finset E) (L : Finset I) (b : I → ι → E)
    (hb : ∀ i ∈ L, Orthonormal ℝ (b i))
    (c : I → E) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) {H : ℝ} (hH : 1 ≤ H)
    (hT : (T.card : ℝ) ≤ exp (3*H)) (hL : (L.card : ℝ) ≤ exp H)
    (hcover : ∀ z : E, (∀ w ∈ T, |⟪z, w⟫| ≤ 4*H * ‖w‖) →
      ∃ j ∈ L, (∑ i, a i * ⟪b j i, z - c j⟫ ^ 2) ≤ 1) :
    ∑ i, log (1+a i) ≤ 2*H+3 := by
  classical
  let _ := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ' : Measure E := Measure.addHaar
  let V := μ'.real (base E)
  have hV : 0 < V := vol_base_pos μ'
  let C := ⋃ w ∈ T, {z : E | 4*H * ‖w‖ < |⟪z, w⟫|}
  let D := ⋃ j ∈ L, {z : E | (∑ i, a i * ⟪b j i, z - c j⟫ ^ 2) ≤ 1}
  have hc : base E ∩ (C ∪ D) = base E := by
    refine Set.inter_eq_self_of_subset_left ?_
    intro z _
    by_cases h : ∀ w ∈ T, |⟪z, w⟫| ≤ 4*H * ‖w‖
    · right
      simpa only [D, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hcover z h
    left
    push Not at h
    simpa only [C, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using h
  have hbound : V ≤ μ'.real (base E ∩ C) + μ'.real (base E ∩ D) := by
    rw [Set.inter_union_distrib_left] at hc
    exact (congrArg (fun A => μ'.real A) hc.symm).le.trans (measureReal_union_le _ _)
  have h1 : μ'.real (base E ∩ C) ≤ (1/2)*V := by
    refine (union_vol μ' (T := T) (F := fun w => {z : E | 4*H * ‖w‖ < |⟪z, w⟫|})
      (fun w _ => abs_cap_vol μ' w (show 0 ≤ 4*H by linarith))).trans ?_
    rw [← mul_assoc 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hT (by positivity)).trans (cap_factor hH)) hV.le
  by_contra! hlarge
  have h2 : μ'.real (base E ∩ D) < (1/2)*V := by
    refine lt_of_le_of_lt (union_vol μ' (T := L) (F := fun j =>
      {z : E | (∑ i, a i * ⟪b j i, z - c j⟫ ^ 2) ≤ 1})
      (fun j hj => partial_vol μ' (hb j hj) (c j) a ha)) ?_
    rw [← mul_assoc _ (exp _), ← mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hL (by positivity)) (det_factor a ha hlarge)) hV
  linarith

end Cover
end Babai
