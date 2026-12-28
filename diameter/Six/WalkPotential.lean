import Six.WalkOrbit
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Stability of the quadratic form B under conditioning

For a law P write M for its mean operator. The mean of gram P is M* M.
The variational formula below bounds the loss in B without appealing to
order reversal under operator inversion. See paper.tex lines 1772–1780 and 1788.
-/

noncomputable section
open Finset Six.WalkCondition
open scoped InnerProductSpace
namespace Six.WalkPotential

variable {G : Type*} [Fintype G] [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ : G → V →ₗᵢ[ℝ] V)
    (hρ : ∀ (g h : G) (x : V), ρ (g * h) x = ρ g (ρ h x))

def meanOp (μ : G → ℝ) : V →ₗ[ℝ] V := ∑ g, μ g • (ρ g).toLinearMap

omit [Group G] in
theorem mean_apply (μ : G → ℝ) (v : V) : meanOp ρ μ v = ∑ g, μ g • ρ g v := by
  simp [meanOp, LinearMap.sum_apply]

include hρ in
theorem gram_inner (μ : G → ℝ) (v w : V) :
    ⟪meanOp ρ (gram μ) v, w⟫_ℝ = ⟪meanOp ρ μ v, meanOp ρ μ w⟫_ℝ := by
  simp only [mean_apply, gram, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h =>
    μ g * (μ h * ⟪ρ h v, ρ g w⟫_ℝ))]
  refine sum_congr rfl fun h _ => ?_
  change _ = μ g * (μ (g * h) * ⟪ρ (g * h) v, ρ g w⟫_ℝ)
  rw [hρ, LinearIsometry.inner_map_map, mul_assoc]

/-- Dirichlet form of the positive walk gram μ. -/
def energy (μ : G → ℝ) (x : V) := ‖x‖ ^ 2 - ‖meanOp ρ μ x‖ ^ 2

include hρ in
theorem displacement {μ : G → ℝ} (hμ : IsLaw μ) (x : V) :
    (∑ g, gram μ g * ‖ρ g x - x‖ ^ 2) = 2 * energy ρ μ x := by
  have hm := gram_inner ρ hρ μ x x
  rw [mean_apply, sum_inner, real_inner_self_eq_norm_sq] at hm
  simp only [real_inner_smul_left] at hm
  calc
    _ = ∑ g, 2 * (gram μ g * ‖x‖ ^ 2 - gram μ g * ⟪ρ g x, x⟫_ℝ) := by
      refine sum_congr rfl fun g _ => ?_
      rw [norm_sub_sq_real, (ρ g).norm_map]
      ring
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib, ← sum_mul, (gram_law hμ).2, one_mul, hm]
      rfl

include hρ in
theorem energy_nonneg {μ : G → ℝ} (hμ : IsLaw μ) (x : V) : 0 ≤ energy ρ μ x := by
  have h : 0 ≤ ∑ g, gram μ g * ‖ρ g x - x‖ ^ 2 :=
    sum_nonneg fun g _ => mul_nonneg ((gram_law hμ).1 g) (sq_nonneg _)
  rw [displacement ρ hρ hμ] at h
  linarith only [h]

/-- The variational expression at w with test vector z. -/
def variation (μ : G → ℝ) (z w : V) := 2 * energy ρ μ (z + w) - 4 * ‖w‖ ^ 2

/-- Value of B at z = (I + M* M) u. -/
def potential (μ : G → ℝ) (u : V) :=
  4 * ⟪u - meanOp ρ (gram μ) u, u + meanOp ρ (gram μ) u⟫_ℝ

include hρ in
theorem solve [FiniteDimensional ℝ V] (μ : G → ℝ) (z : V) :
    ∃ u : V, u + meanOp ρ (gram μ) u = z := by
  let L := (LinearMap.id : V →ₗ[ℝ] V) + meanOp ρ (gram μ)
  have hinj : Function.Injective L := by
    intro x y hxy
    have h : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    change (x - y) + meanOp ρ (gram μ) (x - y) = 0 at h
    have h' := congrArg (fun v => ⟪v, x - y⟫_ℝ) h
    simp only [inner_add_left, gram_inner ρ hρ, real_inner_self_eq_norm_sq, inner_zero_left] at h'
    have hh : ‖x - y‖ ^ 2 = 0 := by
      linarith only [h', sq_nonneg ‖x - y‖, sq_nonneg ‖meanOp ρ μ (x - y)‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
  exact LinearMap.surjective_of_injective hinj z




include hρ in
theorem complete_square (μ : G → ℝ) (u v : V) :
    variation ρ μ (u + meanOp ρ (gram μ) u) ((u - meanOp ρ (gram μ) u) + v) =
      potential ρ μ u - 2 * (‖v‖ ^ 2 + ‖meanOp ρ μ v‖ ^ 2) := by
  unfold variation energy potential
  rw [show u + meanOp ρ (gram μ) u + (u - meanOp ρ (gram μ) u + v) = u + u + v by abel]
  simp only [map_add, norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_add_right,
    inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm (meanOp ρ (gram μ) u) u, gram_inner ρ hρ]
  rw [← gram_inner ρ hρ μ u (meanOp ρ (gram μ) u), real_inner_self_eq_norm_sq]
  ring

include hρ in
theorem variation_max {μ : G → ℝ} {z u : V} (hu : u + meanOp ρ (gram μ) u = z) :
    variation ρ μ z (u - meanOp ρ (gram μ) u) = potential ρ μ u ∧
    ∀ w : V, variation ρ μ z w ≤ potential ρ μ u := by
  subst z
  constructor
  · simpa using complete_square ρ hρ μ u 0
  · intro w
    have h := complete_square ρ hρ μ u (w - (u - meanOp ρ (gram μ) u))
    rw [add_sub_cancel] at h
    exact h.le.trans (sub_le_self _ (by positivity))

omit [Group G] in
private theorem norm_interpolate (x y : V) (t : ℝ) :
    ‖x + t • y‖ ^ 2 =
      t * ‖x + y‖ ^ 2 + (1 - t) * ‖x‖ ^ 2 - t * (1 - t) * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

omit [Group G] in
theorem energy_interpolate (μ : G → ℝ) (x y : V) (t : ℝ) :
    energy ρ μ (x + t • y) =
      t * energy ρ μ (x + y) + (1 - t) * energy ρ μ x - t * (1 - t) * energy ρ μ y := by
  unfold energy
  rw [map_add, map_smul, map_add, norm_interpolate, norm_interpolate]
  ring

variable {μ : G → ℝ}

section Condition
variable [DecidableEq G] {E : Finset G}

include hρ in
theorem condition_energy (hμ : IsLaw μ) (hp : 0 < retained E μ) (x : V) :
    retained E μ ^ 2 * energy ρ (condition E μ) x ≤ energy ρ μ x := by
  have h := gram_condition_test hμ hp (fun g => ‖ρ g x - x‖ ^ 2) (fun _ => sq_nonneg _)
  rw [displacement ρ hρ hμ, displacement ρ hρ (condition_law hμ hp)] at h
  linarith only [h]

include hρ in
theorem variation_condition (hμ : IsLaw μ) (hp : 0.9999 ≤ retained E μ) (z w : V) :
    0.99940008 * variation ρ (condition E μ) z w ≤ variation ρ μ z ((0.9996 : ℝ) • w) := by
  have hp₀ : 0 < retained E μ := by linarith only [hp]
  have hp₂ : 0.9998 ≤ retained E μ ^ 2 := by nlinarith only [hp]
  have h : 0.9998 * energy ρ (condition E μ) (z + w) ≤ energy ρ μ (z + w) :=
    (mul_le_mul_of_nonneg_right hp₂ (energy_nonneg ρ hρ (condition_law hμ hp₀) _)).trans
      (condition_energy ρ hρ hμ hp₀ _)
  have hw : energy ρ μ w ≤ ‖w‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  unfold variation
  rw [energy_interpolate, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  linarith only [h, energy_nonneg ρ hρ hμ z, hw]

include hρ in
/-- The potential loss for the conditioned square is at most 1/0.99940008.
Thus the strict margin in (1784) suffices. -/
theorem potential_condition (hμ : IsLaw μ) (hp : 0.9999 ≤ retained E μ) {z u v : V}
    (hu : u + meanOp ρ (gram μ) u = z)
    (hv : v + meanOp ρ (gram (condition E μ)) v = z) :
    0.99940008 * potential ρ (condition E μ) v ≤ potential ρ μ u := by
  rw [← (variation_max ρ hρ hv).1]
  exact (variation_condition ρ hρ hμ hp z _).trans ((variation_max ρ hρ hu).2 _)

include hρ in
theorem conditioned_bound [FiniteDimensional ℝ V] (hμ : IsLaw μ) (hp : 0.9999 ≤ retained E μ)
    {z u : V} (hu : u + meanOp ρ (gram μ) u = z)
    {s : ℝ} (huB : potential ρ μ u ≤ 0.9993 * s ^ 2) :
    ∃ v : V, v + meanOp ρ (gram (condition E μ)) v = z ∧
      potential ρ (condition E μ) v ≤ s ^ 2 := by
  obtain ⟨v, hv⟩ := solve ρ hρ (condition E μ) z
  exact ⟨v, hv, by linarith only [potential_condition ρ hρ hμ hp hu hv, huB, sq_nonneg s]⟩




end Condition

/-! ## Products of self-adjoint contractions, lines 1776–1785

The inequality in StepBound telescopes under composition. Polarising the
contractivity inequality at u gives the sharp constant for each factor.
-/

/-- A bound on a single summand, with the test vector z kept fixed. -/
def StepBound (A : V →ₗ[ℝ] V) (z : V) (C : ℝ) : Prop :=
  ∀ x, 8 * ⟪x - A x, z⟫_ℝ ≤ 4 * (‖x‖ ^ 2 - ‖A x‖ ^ 2) + C

variable {A B : V →ₗ[ℝ] V} {z : V} {C C' : ℝ}

theorem StepBound.mono (h : StepBound A z C) (hc : C ≤ C') : StepBound A z C' :=
  fun x => (h x).trans (by linarith only [hc])

theorem StepBound.comp (hA : StepBound A z C) (hB : StepBound B z C') :
    StepBound (A.comp B) z (C + C') := by
  intro x
  rw [LinearMap.comp_apply, show x - A (B x) = (x - B x) + (B x - A (B x)) by abel,
    inner_add_left]
  linarith only [hB x, hA (B x)]

theorem StepBound.pow (hA : StepBound A z C) (m : ℕ) :
    StepBound (A ^ m) z (m * C) := by
  induction m with
  | zero =>
    intro x
    simp
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm]
    exact hA.comp ih

theorem StepBound.eval (hA : StepBound A z C) {u : V} (hu : u + A u = z) :
    4 * ⟪u - A u, u + A u⟫_ℝ ≤ C := by
  subst z
  have h := hA u
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm (A u) u,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h ⊢
  linarith only [h]

theorem step_of_contraction (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hc : ∀ x, ‖A x‖ ≤ ‖x‖) {u : V} (hu : u + A u = z) :
    StepBound A z (4 * ⟪u - A u, u + A u⟫_ℝ) := by
  subst z
  intro x
  have hn := pow_le_pow_left₀ (norm_nonneg _) (hc (x - u)) 2
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real] at hn
  simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq]
  linarith only [hn, hs x u, hs u u]

omit [Group G] in
theorem mean_contraction (hμ : IsLaw μ) (x : V) : ‖meanOp ρ μ x‖ ≤ ‖x‖ := by
  rw [mean_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ = ∑ g, μ g * ‖x‖ := sum_congr rfl fun g _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hμ.1 g), (ρ g).norm_map]
    _ ≤ _ := by rw [← sum_mul, hμ.2, one_mul]

include hρ in
theorem gram_symmetric (μ : G → ℝ) (x y : V) :
    ⟪meanOp ρ (gram μ) x, y⟫_ℝ = ⟪x, meanOp ρ (gram μ) y⟫_ℝ := by
  rw [real_inner_comm (meanOp ρ (gram μ) y) x, gram_inner ρ hρ, gram_inner ρ hρ,
    real_inner_comm]

include hρ in
theorem gram_step (hμ : IsLaw μ) {u : V} (hu : u + meanOp ρ (gram μ) u = z) :
    StepBound (meanOp ρ (gram μ)) z (potential ρ μ u) :=
  step_of_contraction (gram_symmetric ρ hρ μ) (mean_contraction ρ (gram_law hμ)) hu

include hρ in
theorem mean_mix (w μ : G → ℝ) (x : V) :
    meanOp ρ (mix w μ) x = meanOp ρ w (meanOp ρ μ x) := by
  simp only [mean_apply, mix, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h => (w g * μ (g⁻¹ * h)) • ρ h x)]
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_sum, map_smul, smul_sum, hρ, mul_smul]




/-- Dirichlet form for a single, possibly nonpositive, symmetric factor. -/
def defect (A : V →ₗ[ℝ] V) (x : V) := ⟪x - A x, x⟫_ℝ

theorem defect_nonneg (hc : ∀ x, ‖A x‖ ≤ ‖x‖) (x : V) : 0 ≤ defect A x := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) (hc x) 2
  unfold defect
  rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hd := sq_nonneg ‖A x - x‖
  rw [norm_sub_sq_real] at hd
  linarith only [hd, hn]

/-- A rational version of the estimate with coefficient 1 + √2 in
lines 1529 and 1780. Positivity at x − 2.415 A x suffices. -/
theorem one_drop (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hc : ∀ x, ‖A x‖ ≤ ‖x‖) (x : V) :
    2 * (‖x‖ ^ 2 - ‖A x‖ ^ 2) ≤ 2.415 * (defect A x + defect A (A x)) := by
  have h := defect_nonneg hc (x - (2.415 : ℝ) • A x)
  have hx := defect_nonneg hc x
  simp only [defect, map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h hx ⊢
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  have h1 := hs (A x) x
  rw [real_inner_self_eq_norm_sq] at h1
  linarith only [h, hx, h1, hs x x]

theorem two_drop (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hc : ∀ x, ‖A x‖ ≤ ‖x‖) (u : V) :
    4 * ⟪u - A (A u), u + A (A u)⟫_ℝ ≤ 2.415 * (2 * defect A (u + A (A u))) := by
  have he : defect A (u + A (A u)) = defect A u + 2 * defect A (A u) + defect A (A (A u)) := by
    simp only [defect, map_add, inner_sub_left, inner_add_left, inner_add_right]
    linarith only [hs (A u) u, hs u (A u), hs (A (A u)) u, hs (A u) (A u)]
  rw [he, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm (A (A u)) u]
  linarith only [one_drop hs hc u, one_drop hs hc (A u)]

omit [Group G] in
theorem mean_displacement (hμ : IsLaw μ) (x : V) :
    (∑ g, μ g * ‖ρ g x - x‖ ^ 2) = 2 * defect (meanOp ρ μ) x := by
  calc
    _ = ∑ g, 2 * (μ g * ‖x‖ ^ 2 - μ g * ⟪ρ g x, x⟫_ℝ) := by
      refine sum_congr rfl fun g _ => ?_
      rw [norm_sub_sq_real, (ρ g).norm_map]
      ring
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib, ← sum_mul, hμ.2, one_mul, defect, inner_sub_left,
        real_inner_self_eq_norm_sq, mean_apply, sum_inner]
      simp only [real_inner_smul_left]

include hρ in
theorem symmetric_square (hs : ∀ x y, ⟪meanOp ρ μ x, y⟫_ℝ = ⟪x, meanOp ρ μ y⟫_ℝ)
    (x : V) : meanOp ρ (gram μ) x = meanOp ρ μ (meanOp ρ μ x) := by
  apply ext_inner_right ℝ
  intro y
  rw [gram_inner ρ hρ, hs (meanOp ρ μ x)]

include hρ in
theorem symmetric_step [FiniteDimensional ℝ V] (hμ : IsLaw μ)
    (hs : ∀ x y, ⟪meanOp ρ μ x, y⟫_ℝ = ⟪x, meanOp ρ μ y⟫_ℝ) (z : V) :
    StepBound (meanOp ρ (gram μ)) z (2.415 * (∑ g, μ g * ‖ρ g z - z‖ ^ 2)) := by
  obtain ⟨u, hu⟩ := solve ρ hρ μ z
  apply (gram_step ρ hρ hμ hu).mono
  rw [potential, mean_displacement ρ hμ, ← hu, symmetric_square ρ hρ hs]
  exact two_drop hs (mean_contraction ρ hμ) u

include hρ in
theorem mix_step {w : G → ℝ} (hs : ∀ x y, ⟪meanOp ρ μ x, y⟫_ℝ = ⟪x, meanOp ρ μ y⟫_ℝ)
    (hμ : StepBound (meanOp ρ μ) z C) (hw : StepBound (meanOp ρ (gram w)) z C') :
    StepBound (meanOp ρ (gram (mix w μ))) z (2 * C + C') := by
  have he : meanOp ρ (gram (mix w μ)) =
      (meanOp ρ μ).comp ((meanOp ρ (gram w)).comp (meanOp ρ μ)) := by
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [gram_inner ρ hρ, mean_mix ρ hρ, mean_mix ρ hρ, LinearMap.comp_apply,
      LinearMap.comp_apply, hs, gram_inner ρ hρ]
  rw [he]
  exact (hμ.comp (hw.comp hμ)).mono (by linarith)




/-! ## Application to the powers used in the entropy estimate, lines 1803–1825 -/

open Six.WalkOrbit

omit [Fintype G] in
include hρ in
theorem rep_one (x : V) : ρ 1 x = x := by
  apply (ρ 1).injective
  rw [← hρ, one_mul]

include hρ in
theorem mean_symmetric (hs : ∀ g, μ g⁻¹ = μ g) (x y : V) :
    ⟪meanOp ρ μ x, y⟫_ℝ = ⟪x, meanOp ρ μ y⟫_ℝ := by
  rw [mean_apply, mean_apply, sum_inner, inner_sum]
  rw [← Equiv.sum_comp (Equiv.inv G) (fun g => ⟪x, μ g • ρ g y⟫_ℝ)]
  refine sum_congr rfl fun g _ => ?_
  change _ = ⟪x, μ g⁻¹ • ρ g⁻¹ y⟫_ℝ
  rw [hs, real_inner_smul_right, real_inner_smul_left,
    ← (ρ g).inner_map_map x (ρ g⁻¹ y), ← hρ, mul_inv_cancel, rep_one ρ hρ]

theorem StepBound.displacement (hA : StepBound A z C) :
    2 * defect A z ≤ C := by
  have h := hA ((1/2 : ℝ) • z)
  rw [map_smul, ← smul_sub, real_inner_smul_left, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at h
  rw [defect, inner_sub_left, real_inner_self_eq_norm_sq]
  linarith only [h, sq_nonneg ‖A z - z‖, norm_sub_sq_real (A z) z]

variable [DecidableEq G]

include hρ in
theorem mean_power (μ : G → ℝ) (m : ℕ) :
    meanOp ρ (power μ m) = meanOp ρ μ ^ m := by
  induction m with
  | zero =>
    ext x
    simp [power, mean_apply, WalkKernel.oneLaw, ite_smul, rep_one ρ hρ]
  | succ m ih =>
    ext x
    rw [power, mean_mix ρ hρ, ih, pow_succ']
    rfl

include hρ in
theorem power_cost (hμ : IsLaw μ) (h : StepBound (meanOp ρ μ) z C) (m : ℕ) :
    (∑ g, power μ m g * ‖ρ g z - z‖ ^ 2) ≤ m * C := by
  rw [mean_displacement ρ (power_law hμ m), mean_power ρ hρ]
  exact (h.pow m).displacement

omit [DecidableEq G] in
theorem expect_mix (w μ f : G → ℝ) :
    (∑ g, mix w μ g * f g) = ∑ u, w u * ∑ h, μ h * f (u * h) := by
  simp only [mix, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft u) (fun h => w u * μ (u⁻¹ * h) * f h)]
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_sum, mul_assoc]

/-! ## Identifying the collision trace with the even power of the walk -/

omit [DecidableEq G] in
theorem mix_assoc (u w ν : G → ℝ) : mix (mix u w) ν = mix u (mix w ν) := by
  funext g
  change (∑ h, mix u w h * ν (h⁻¹ * g)) = _
  rw [expect_mix u w (fun h => ν (h⁻¹ * g))]
  simp only [mix, mul_inv_rev, mul_assoc]

theorem power_add (μ : G → ℝ) (m n : ℕ) :
    power μ (m + n) = mix (power μ m) (power μ n) := by
  induction m with
  | zero =>
    funext g
    simp [power, mix, WalkKernel.oneLaw]
  | succ m ih =>
    rw [Nat.succ_add, power, ih, power, mix_assoc]

theorem power_one (μ : G → ℝ) : power μ 1 = μ := by
  funext g
  simp [power, mix, WalkKernel.oneLaw, inv_mul_eq_one]

theorem power_inv (hs : ∀ g, μ g⁻¹ = μ g) (m : ℕ) (g : G) :
    power μ m g⁻¹ = power μ m g := by
  induction m generalizing g with
  | zero => simp [power, WalkKernel.oneLaw]
  | succ m ih =>
    conv_lhs => rw [power]
    conv_rhs => rw [power_add, power_one]
    unfold mix
    rw [← Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun h => μ h * power μ m (h⁻¹ * g⁻¹))]
    refine sum_congr rfl fun h _ => ?_
    have hh := hs (g⁻¹ * h)
    rw [mul_inv_rev, inv_inv] at hh
    simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one,
      ih, hh, mul_comm (μ (g⁻¹ * h))]

/-- Two independent samples of a reversible walk, or a single walk
of twice the length, give exactly the same weights. -/
theorem gram_power (μ : G → ℝ) (m : ℕ) :
    gram (power (gram μ) m) = power (gram μ) (2 * m) := by
  rw [two_mul, power_add]
  funext g
  change (∑ h, power (gram μ) m h * power (gram μ) m (h * g)) = _
  unfold mix
  rw [← Equiv.sum_comp (Equiv.inv G) (fun h =>
    power (gram μ) m h * power (gram μ) m (h⁻¹ * g))]
  refine sum_congr rfl fun h _ => ?_
  change power (gram μ) m h * power (gram μ) m (h * g) =
    power (gram μ) m (h⁻¹) * power (gram μ) m (h⁻¹⁻¹ * g)
  rw [inv_inv, power_inv (gram_symm μ)]

include hρ in
/-- The tuple list bound requires only the original law and its quadratic
cost bound, the collision trace at the chosen power and the radius inequality.
No separate cost hypotheses for each of the twenty draws are needed. -/
theorem tuple_list_potential {n t : ℕ} [MulAction G (Fin t ↪ Fin n)]
    {F : Finset (Fin n)} (hL : 22000 ≤ Real.log (n : ℝ)) (ht : 1 ≤ t)
    (htn : (t : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    {W : Finset G} (hsym : ∀ g ∈ W, g⁻¹ ∈ W) (hμ : IsLaw μ)
    {m : ℕ} (htrace : fixedTrace (Fin t ↪ Fin n) (power (gram μ) (2 * m)) ≤ 3/2)
    {u : V} (hu : u + meanOp ρ (gram μ) u = z) (hB : potential ρ μ u ≤ C)
    {r : ℝ} (hr : 0 < r) (hball : ∀ g, ‖ρ g z - z‖ ≤ r → g ∈ W)
    (hrc : 20 * m * C ≤ r ^ 2)
    {D : ℝ} (hD : ∀ y, ((images (starts F t) W y).card : ℝ) ≤ Real.exp D) :
    0.447 * (t * Real.log (n:ℝ)) ≤ D := by
  rw [← gram_power μ m] at htrace
  have hp := power_law (gram_law hμ) m
  have h : StepBound (meanOp ρ (power (gram μ) m)) z (m * C) := by
    rw [mean_power ρ hρ]
    exact ((gram_step ρ hρ hμ hu).mono hB).pow m
  apply tuple_list hL ht htn hF hsym hp htrace hr hball _ hD
  intro i _
  refine (power_cost ρ hρ hp h (i+1)).trans ?_
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left hrc (by positivity : 0 ≤ (i : ℝ) + 1)]




/-! ## Finite form of the inductive step, lines 1782–1794 -/

omit [DecidableEq G] in
include hρ in
theorem mixed_cost {w : G → ℝ} (hw : IsLaw w) (hμ : IsLaw μ) (z : V) :
    (∑ g, mix w μ g * ‖ρ g z - z‖ ^ 2) ≤
      1.16 * (∑ g, μ g * ‖ρ g z - z‖ ^ 2) + 7.25 * (∑ g, w g * ‖ρ g z - z‖ ^ 2) := by
  rw [expect_mix w μ (fun g => ‖ρ g z - z‖ ^ 2)]
  have ht (g h : G) : ‖ρ (g * h) z - z‖ ^ 2 ≤
      1.16 * ‖ρ h z - z‖ ^ 2 + 7.25 * ‖ρ g z - z‖ ^ 2 := by
    have hd := dist_triangle (ρ g (ρ h z)) (ρ g z) z
    simp only [dist_eq_norm] at hd
    rw [← map_sub, (ρ g).norm_map] at hd
    rw [hρ]
    exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans (by
      linarith only [sq_nonneg (0.4 * ‖ρ h z - z‖ - 2.5 * ‖ρ g z - z‖)])
  calc
    _ ≤ ∑ u, w u * (1.16 * (∑ g, μ g * ‖ρ g z - z‖ ^ 2) + 7.25 * ‖ρ u z - z‖ ^ 2) := by
      refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hw.1 u)
      calc
        _ ≤ ∑ g, (1.16 * (μ g * ‖ρ g z - z‖ ^ 2) + μ g * (7.25 * ‖ρ u z - z‖ ^ 2)) := by
          refine sum_le_sum fun g _ => ?_
          linarith only [mul_le_mul_of_nonneg_left (ht u g) (hμ.1 g)]
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← sum_mul, hμ.2, one_mul]
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [← sum_mul, hw.2, one_mul]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype G] in
theorem uniform_symm {W : Finset G} (hs : ∀ g ∈ W, g⁻¹ ∈ W) (g : G) :
    uniform W g⁻¹ = uniform W g := by
  have he : g⁻¹ ∈ W ↔ g ∈ W :=
    ⟨fun h => by simpa using hs g⁻¹ h, hs g⟩
  simp only [uniform, he]

theorem symmetric_power (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (m : ℕ) (x y : V) :
    ⟪(A ^ m) x, y⟫_ℝ = ⟪x, (A ^ m) y⟫_ℝ := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    exact (hs ((A ^ m) x) y).trans (ih x (A y))

include hρ in
theorem mixed_power [FiniteDimensional ℝ V] {w : G → ℝ}
    (hw : IsLaw w) (hs : ∀ g, w g⁻¹ = w g) (hμ : IsLaw μ)
    {u : V} (hu : u + meanOp ρ (gram μ) u = z) (hB : potential ρ μ u ≤ C)
    {R : ℝ} (hwcost : (∑ g, w g * ‖ρ g z - z‖ ^ 2) ≤ R) (m : ℕ) :
    let P := mix w (power (gram μ) m)
    (∑ g, P g * ‖ρ g z - z‖ ^ 2) ≤ 1.16 * (m * C) + 7.25 * R ∧
      StepBound (meanOp ρ (gram P)) z (2 * (m * C) + 2.415 * R) := by
  have hA := (gram_step ρ hρ hμ hu).mono hB
  constructor
  · exact (mixed_cost ρ hρ hw (power_law (gram_law hμ) m) z).trans
      (add_le_add (mul_le_mul_of_nonneg_left (power_cost ρ hρ (gram_law hμ) hA m) (by norm_num))
        (mul_le_mul_of_nonneg_left hwcost (by norm_num)))
  · apply mix_step ρ hρ
    · rw [mean_power ρ hρ]
      exact symmetric_power (gram_symmetric ρ hρ μ) m
    · rw [mean_power ρ hρ]
      exact hA.pow m
    · exact (symmetric_step ρ hρ hw (mean_symmetric ρ hρ hs) z).mono
        (mul_le_mul_of_nonneg_left hwcost (by norm_num))

include hρ in
/-- One transition, with retained mass, probability, trace, identity atom,
support and quadratic cost all controlled for the same law. -/
theorem transition [FiniteDimensional ℝ V]
    (X : Type*) [Fintype X] [MulAction G X] [DecidableEq X]
    {W : Finset G} (hW : W.Nonempty) (hsym : ∀ g ∈ W, g⁻¹ ∈ W)
    (hμ : IsLaw μ) {u : V} (hu : u + meanOp ρ (gram μ) u = z)
    {s b T c : ℝ} (hs : 0 < s) (hb : 100 ≤ b)
    (hB : potential ρ μ u ≤ (s / 32.6) ^ 2)
    (hshort : ∀ g ∈ W, ‖ρ g z - z‖ ≤ s / 9)
    (hvol : Real.exp (1.33 * T) ≤ W.card) (hT : 2 ≤ Real.exp (0.01 * T))
    (htrace : fixedTrace X (power (gram μ) 1024) ≤ 3 / 2 - c)
    (hc : 3 / b ^ 2 ≤ c) :
    let P := mix (uniform W) (power (gram μ) 512)
    let E := ball (fun g => ‖ρ g z - z‖) (s * b)
    let Z := condition E P
    0.9999 ≤ retained E P ∧ IsLaw Z ∧ IsLaw (gram Z) ∧ (∀ g, gram Z g⁻¹ = gram Z g) ∧
      (∑ g, Z g * ‖ρ g z - z‖ ^ 2) ≤ (0.82 * s) ^ 2 ∧ fixedTrace X (gram Z) ≤ 3 / 2 ∧
      gram Z 1 ≤ Real.exp (-(1.32 * T)) ∧ (∀ g, Z g ≠ 0 → ‖ρ g z - z‖ ≤ s * b) ∧
      ∃ v : V, v + meanOp ρ (gram Z) v = z ∧ potential ρ Z v ≤ s ^ 2 := by
  let P := mix (uniform W) (power (gram μ) 512)
  let D := fun g => ‖ρ g z - z‖
  let E := ball D (s * b)
  have hU := uniform_law hW
  have hY := power_law (gram_law hμ) 512
  have hP : IsLaw P := mix_law hU hY
  have hwcost : ∑ g, uniform W g * ‖ρ g z - z‖ ^ 2 ≤ (s / 9) ^ 2 := by
    calc
      _ ≤ ∑ g, uniform W g * (s / 9) ^ 2 := by
        refine sum_le_sum fun g _ => ?_
        by_cases hg : g ∈ W
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hshort g hg) 2) (hU.1 g)
        · simp [uniform, hg]
      _ = _ := by rw [← sum_mul, hU.2, one_mul]
  obtain ⟨hcost, hstep⟩ := mixed_power ρ hρ hU (uniform_symm hsym) hμ hu hB hwcost 512
  have hcost' : ∑ g, P g * D g ^ 2 ≤ (0.81 * s) ^ 2 :=
    hcost.trans (by norm_num; linarith only [sq_nonneg s])
  have hb' : 50 ≤ b := by linarith only [hb]
  have hp : 0.9999 ≤ retained E P := by
    refine le_trans ?_ (retained_cost hP D hs hb' hcost').1
    have hb₂ : 10000 ≤ b ^ 2 := by nlinarith only [hb]
    rw [le_sub_comm, div_le_iff₀ (by linarith only [hb₂] : 0 < b ^ 2)]
    linarith only [hb₂]
  have ht : fixedTrace X (gram (power (gram μ) 512)) ≤ 3 / 2 - c := by
    rw [gram_power]
    exact htrace
  obtain ⟨hZ, hG, hS, hD, hF, h1, hL⟩ :=
    conditioned_walk X hY hW D hs hb' hcost' hvol hT ht hc
  refine ⟨hp, hZ, hG, hS, hD, hF, h1, hL, ?_⟩
  obtain ⟨a, ha⟩ := solve ρ hρ P z
  apply conditioned_bound ρ hρ hP hp ha
  exact (hstep.eval ha).trans (by norm_num; linarith only [sq_nonneg s])




end Six.WalkPotential
