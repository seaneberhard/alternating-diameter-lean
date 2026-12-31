import Formation.Step28
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/WalkPotential.lean -/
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
end
end

section
/- Six/BlockTransfer.lean -/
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
end

section
/- Six/BlockInitial.lean -/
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
end

section
/- Six/BlockGram.lean -/
/-!
The law at the end of the power walk in paper.tex 3244–3308. Each starting
power d is even, so a single Gram construction gives the law at that power.
The tuple hypothesis yields the test needed by Six.OnAlt.small_return.
-/

namespace Six.BlockGram

open Real GroupDiameter Babai.Alt OnAlt BlockNext WalkCondition WalkOrbit
  WalkPotential TraceRegular PowerPrice

noncomputable section

variable {n t : ℕ}

/-- The finite past-threshold test, at the last tuple exponent 0.125. -/
theorem threshold (hn : 10 ^ 15 ≤ log (n : ℝ)) (ht : t ≤ n)
    (hx : (n : ℝ) ^ (0.125 : ℝ) ≤ t) :
    PastThreshold n t ∧ 0.125 * log (n : ℝ) ≤ log (t : ℝ) := by
  have hn' : (1 : ℝ) < n := (Real.log_pos_iff (Nat.cast_nonneg n)).mp (by linarith)
  have hn0 := zero_lt_one.trans hn'
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_rpow hn0] at hl
  let z := 0.125 * log (n : ℝ)
  have hz : 10 ^ 12 ≤ z := by unfold z; linarith
  have hz' : 0 < z := by linarith
  have hq : (z/2)^2 ≤ (t : ℝ) := by
    apply le_trans _ hx
    rw [Real.rpow_def_of_pos hn0, mul_comm (log (n : ℝ))]
    change (z/2)^2 ≤ Real.exp z
    calc
      _ ≤ Real.exp (z/2)^2 := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (z/2)]) _
      _ = _ := by rw [pow_two, ← Real.exp_add, add_halves]
  refine ⟨⟨?_, ht, ?_⟩, hl⟩
  · have h2 : (2 : ℝ) ≤ t := (show (2 : ℝ) ≤ (z/2)^2 by nlinarith only [hz]).trans hq
    exact_mod_cast h2
  · apply le_trans _ (mul_le_mul hq hl hz'.le (Nat.cast_nonneg _))
    have he : log (n : ℝ) = 8 * z := by unfold z; ring
    change 10 ^ 6 * log (n : ℝ) ^ 2 ≤ (z / 2) ^ 2 * z
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg z), sq_nonneg z]

theorem law {i : Fin 4} {ν : A n → ℝ}
    (ht : t ≤ n) (hν : IsLaw ν)
    (htrace : fixedTrace (Tuple n t) (power (gram ν) (d i)) ≤ 3/2) :
    ∃ μ : Law (A n), μ.mass = power (gram ν) (d i) ∧
      Mixes (extend μ) t ∧ PositiveDefinite (extend μ) ∧ (K μ.mass).PosSemidef := by
  have hy := power_law (gram_law hν) (d i)
  let μ := Law.ofMass (power (gram ν) (d i)) hy.1 hy.2
  have hm : μ.mass = power (gram ν) (d i) := by
    funext g
    exact Law.mass_ofMass _ _ _ _
  have he : 2 * (d i / 2) = d i := by fin_cases i <;> decide
  refine ⟨μ, hm, BlockMix.of_gram ht (power_law (gram_law hν) (d i / 2)) ?_ ?_⟩
  · rw [hm, gram_power, he]
  · rw [hm]
    exact htrace

theorem terminal {i : Fin 4} {ν : A n → ℝ}
    (hn : 10 ^ 15 ≤ log (n : ℝ)) (ht : t ≤ n) (hx : (n : ℝ) ^ (0.125 : ℝ) ≤ t)
    (hν : IsLaw ν) (htrace : fixedTrace (Tuple n t) (power (gram ν) (d i)) ≤ 3/2) :
    ∃ μ : Law (A n), μ.mass = power (gram ν) (d i) ∧
      Test (extend μ) 0.125 0 ∧ (K μ.mass).PosSemidef := by
  obtain ⟨past, hlog⟩ := threshold hn ht hx
  obtain ⟨μ, hm, mix, pd, psd⟩ := law ht hν htrace
  refine ⟨μ, hm, ⟨pd, by norm_num, by norm_num, by norm_num,
    t, 1, past, ?_, ?_, ?_⟩, psd⟩
  · linarith only [hlog, hn]
  · rw [Nat.cast_one]
    exact Real.one_le_rpow ((Real.log_pos_iff (Nat.cast_nonneg n)).mp (by linarith only [hn])).le (by norm_num)
  · simpa only [pow_one] using mix

end
end Six.BlockGram
end

section
/- Six/WalkPower.lean -/
/-!
# Consecutive powers of a positive walk

Paper, lines 1619–1637 and 1681–1689. We index the nonconstant harmonic
eigenvalues with repetition. This keeps the common spectrum of all powers
explicit. The low-level argument generalises the fixed power comparison in
`Sharper/SharpThin.lean`. At high levels we compare to the auxiliary tuple size.
-/

noncomputable section
namespace Six.WalkPower

open Real Finset

variable {k t v a m : ℕ} {x β L : ℝ}

/-- Compare two binomial coefficients by comparing the individual factors
in their falling factorials. -/
lemma chooseScale {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hv : k ≤ v) (ht : k ≤ t)
    (h : ∀ j : ℕ, j < k → u * ((v : ℝ) - j) ≤ w * ((t : ℝ) - j)) :
    u ^ k * (v.choose k : ℝ) ≤ w ^ k * (t.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega) (by omega) (fun j hj => h j (by omega))
    have eq (n : ℕ) (hn : k ≤ n) : (n.choose (k+1) : ℝ) * (k + 1 : ℝ) =
        n.choose k * ((n : ℝ) - k) := by
      have e := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn] using e
    have hv' : (k : ℝ) ≤ v := Nat.cast_le.mpr (by omega)
    have z := mul_le_mul prev (h k (by omega)) (mul_nonneg hu (sub_nonneg.mpr hv'))
      (by positivity)
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < k + 1 by positivity)
    rw [mul_assoc, mul_assoc (w ^ _), eq v (by omega), eq t (by omega), pow_succ, pow_succ]
    linarith only [z]

lemma copiesLower (hk : 4 * k ≤ t) : (4 : ℝ) ^ k ≤ t.choose k := by
  have h : 4 * (k : ℝ) ≤ t := by exact_mod_cast hk
  have b := chooseScale (k := k) (v := k) (t := t) (u := 4) (w := 1)
    (by norm_num) (by norm_num) le_rfl (by omega)
    (fun j _ => by linarith only [h, Nat.cast_nonneg (α := ℝ) j])
  simpa using b

/-- The new multiplicity on a low level has growth at most exp(.094 k / m). -/
lemma copiesUpper (hm : 0 < m) (hk : 4 * k ≤ t) (htv : t ≤ v)
    (hstep : (m : ℝ) * (v - (t : ℝ)) ≤ 141 / 2000 * t) :
    (v.choose k : ℝ) ≤ exp (47 / (500 * (m : ℝ))) ^ k * t.choose k := by
  have mp : 0 < (m : ℝ) := by positivity
  have h : 4 * (k : ℝ) ≤ t := by exact_mod_cast hk
  rw [← one_mul (v.choose k : ℝ), ← one_pow k]
  apply chooseScale (by norm_num) (by positivity) (by omega) (by omega)
  intro j hj
  have hj' : (j : ℝ) < k := by exact_mod_cast hj
  have p : 0 ≤ (t : ℝ) - j := by linarith only [h, hj', Nat.cast_nonneg (α := ℝ) j]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) p)
  field_simp
  linarith only [hstep, h, hj']

/-- One extra power pays for all new copies, with a gain of exp(-k/m)
on each nonconstant level up to t/4. -/
lemma lowLevel (hm : 0 < m) (hk : 4 * k ≤ t) (htv : t ≤ v)
    (hstep : (m : ℝ) * (v - (t : ℝ)) ≤ 141 / 2000 * t)
    (hx : 0 ≤ x) (hcost : (t.choose k : ℝ) * x ^ m ≤ 1) :
    (v.choose k : ℝ) * x ^ (m+1) ≤
      exp (-(k : ℝ) / m) * ((t.choose k : ℝ) * x ^ m) := by
  let u := exp (47 / (500 * (m : ℝ)))
  let w := exp (-1 / (m : ℝ))
  have mp : 0 < (m : ℝ) := by positivity
  have price : u ^ m ≤ w ^ m * 4 := by
    unfold u w
    rw [← exp_nat_mul, ← exp_nat_mul, show (m : ℝ) * (47 / (500 * (m : ℝ))) =
      47 / 500 by field_simp, show (m : ℝ) * (-1 / (m : ℝ)) = -1 by field_simp]
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity)
      (by norm_num), log_exp, log_exp, log_four_eq]
    linarith only [Real.log_two_gt_d9]
  have hu : 0 < u := exp_pos _
  have hw : 0 < w := exp_pos _
  have lim : (u ^ k * x) ^ m ≤ (w ^ k) ^ m := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k m, pow_mul, pow_mul]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) price k)
      (show 0 ≤ x ^ m by positivity)).trans
    rw [mul_pow, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul_of_nonneg_right (copiesLower hk) (by positivity)).trans hcost)
  have gain : u ^ k * x ≤ w ^ k :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) hm.ne').mp lim
  have grow : (v.choose k : ℝ) ≤ u ^ k * t.choose k := copiesUpper hm hk htv hstep
  have ew : exp (-(k : ℝ) / m) = w ^ k := by
    unfold w
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [pow_succ, ew]
  apply (mul_le_mul_of_nonneg_right grow (show 0 ≤ x ^ m * x by positivity)).trans
  calc
    _ = u ^ k * x * ((t.choose k : ℝ) * x ^ m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right gain (by positivity)

/-- The ratio at a high level decays exponentially in the unused tuple places. -/
lemma highLevel (ha : 0 < a) (hva : v ≤ a) (hk : t ≤ 4 * k) :
    (v.choose k : ℝ) ≤ exp (-(((a : ℝ) - v) * t / (4 * a))) * a.choose k := by
  by_cases kv : k ≤ v
  · have ap : 0 < (a : ℝ) := by positivity
    have va : (v : ℝ) ≤ a := by exact_mod_cast hva
    have ck : (v.choose k : ℝ) ≤ ((v : ℝ) / a) ^ k * a.choose k := by
      rw [← one_mul (v.choose k : ℝ), ← one_pow k]
      apply chooseScale (by norm_num) (by positivity) kv (by omega)
      intro j _
      have hj := mul_le_mul_of_nonneg_right va (Nat.cast_nonneg (α := ℝ) j)
      field_simp
      linarith only [hj]
    apply ck.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have e : (v : ℝ) / a ≤ exp (-(((a : ℝ) - v) / a)) := by
      apply le_trans _ (add_one_le_exp _)
      field_simp
      linarith
    apply (pow_le_pow_left₀ (by positivity) e k).trans
    rw [← exp_nat_mul, Real.exp_le_exp]
    have hk' : (t : ℝ) ≤ 4 * k := by exact_mod_cast hk
    have h := mul_le_mul_of_nonneg_left hk' (sub_nonneg.mpr va)
    field_simp
    linarith only [h]
  · rw [Nat.choose_eq_zero_of_lt (by omega : v < k), Nat.cast_zero]
    positivity

variable {ι : Type*} [Fintype ι] {lev : ι → ℕ} {eig : ι → ℝ}

/-- The constant vector contributes 1. All other eigenvalues occur once per
copy at their harmonic level. -/
def trace (lev : ι → ℕ) (eig : ι → ℝ) (t m : ℕ) : ℝ :=
  1 + ∑ i, (t.choose (lev i) : ℝ) * (eig i) ^ m

/-- Paper, lines 1685–1689. Split the finite sum at t/4. -/
theorem shorten {M : ℕ} (hlev : ∀ i, 1 ≤ lev i) (heig : ∀ i, 0 ≤ eig i)
    (hm : 0 < m) (hM : m ≤ M) (htv : t ≤ v) (hva : v ≤ a) (ha : 0 < a)
    (hstep : (m : ℝ) * (v - (t : ℝ)) ≤ 141 / 2000 * t)
    (hold : trace lev eig t m ≤ 3 / 2) :
    trace lev eig v (m+1) ≤ 1 + exp (-(1 / M)) / 2 +
      exp (-(((a : ℝ) - v) * t / (4 * a))) * trace lev eig a (m+1) := by
  have Mp : 0 < M := hm.trans_le hM
  unfold trace at hold ⊢
  have nonneg (r s : ℕ) (i : ι) : 0 ≤ (r.choose (lev i) : ℝ) * eig i ^ s :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (heig i) s)
  have each (i : ι) (hi : i ∈ (univ : Finset ι)) :
      (v.choose (lev i) : ℝ) * eig i ^ (m+1) ≤
        exp (-(1 / M)) * ((t.choose (lev i) : ℝ) * eig i ^ m) +
        exp (-(((a : ℝ) - v) * t / (4 * a))) *
          ((a.choose (lev i) : ℝ) * eig i ^ (m+1)) := by
    rcases le_total (4 * lev i) t with low | high
    · have cost : (t.choose (lev i) : ℝ) * eig i ^ m ≤ 1 :=
        (single_le_sum (f := fun j => (t.choose (lev j) : ℝ) * eig j ^ m)
          (fun j _ => nonneg _ _ j) hi).trans (by linarith only [hold])
      have e : exp (-(lev i : ℝ) / m) ≤ exp (-(1 / M)) := by
        have h1 : (1 : ℝ) ≤ lev i := by exact_mod_cast hlev i
        have h2 : (m : ℝ) ≤ M := by exact_mod_cast hM
        rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity)
          (by positivity)]
        linarith only [h2, mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) M)]
      exact le_add_of_le_of_nonneg
        ((lowLevel hm low htv hstep (heig i) cost).trans
          (mul_le_mul_of_nonneg_right e (nonneg _ _ i)))
        (mul_nonneg (exp_pos _).le (nonneg _ _ i))
    · exact le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (nonneg _ _ i))
        ((mul_le_mul_of_nonneg_right (highLevel ha hva high)
          (pow_nonneg (heig i) _)).trans_eq (mul_assoc ..))
  have combined := Finset.sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at combined
  linarith only [combined, mul_le_mul_of_nonneg_left hold (exp_pos (-(1 / M))).le,
    exp_pos (-(((a : ℝ) - v) * t / (4 * a)))]

/-- Lines 1625–1637. The exponent m is the current power. -/
def nextSize (β : ℝ) (m t : ℕ) : ℕ := ⌈(1 + β / (m + 1)) * t⌉₊

def auxSize (β : ℝ) (m t : ℕ) : ℕ := t + ⌊((β + 1 / 100000) * t) / (m + 1)⌋₊

/-- Rounding the two sizes leaves a linear gap in the high-level estimate. -/
lemma rounding (ht : 10 ^ 16 ≤ (t : ℝ)) (hm : m < 1024)
    (hb : 0 ≤ β) (hB : β ≤ 17 / 400) :
    t ≤ nextSize β m t ∧
    (m : ℝ) * ((nextSize β m t : ℝ) - t) ≤ 9 / 200 * t ∧
    (auxSize β m t : ℝ) ≤ 2 * t ∧
    (t : ℝ) / 102400000 - 2 ≤ (auxSize β m t : ℝ) - nextSize β m t := by
  have tp := Nat.cast_nonneg (α := ℝ) t
  have mp := Nat.cast_nonneg (α := ℝ) m
  have hM : (m : ℝ) + 1 ≤ 1024 := by exact_mod_cast (show m + 1 ≤ 1024 by omega)
  have np : 0 < (m : ℝ) + 1 := by positivity
  have lo : (1 + β / (m + 1)) * t ≤ (nextSize β m t : ℝ) := Nat.le_ceil _
  have up : (nextSize β m t : ℝ) < (1 + β / (m + 1)) * t + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have sep : (1 + β / (m + 1)) * t = (t : ℝ) + β * t / (m + 1) := by ring
  rw [sep] at lo up
  have before : (t : ℝ) ≤ nextSize β m t :=
    le_trans (le_add_of_nonneg_right (by positivity)) lo
  have hbt := mul_le_mul_of_nonneg_right hB tp
  have flo : (t : ℝ) + ((β + 1 / 100000) * t) / (m + 1) <
      (auxSize β m t : ℝ) + 1 := by
    rw [auxSize, Nat.cast_add, add_assoc]
    exact add_lt_add_right (Nat.lt_floor_add_one _) _
  have fup : (auxSize β m t : ℝ) ≤ (t : ℝ) + ((β + 1 / 100000) * t) / (m + 1) := by
    rw [auxSize, Nat.cast_add]
    exact add_le_add_right (Nat.floor_le (by positivity)) _
  refine ⟨Nat.cast_le.mp before, ?_, ?_, ?_⟩
  · have h : ((nextSize β m t : ℝ) - t - 1) * (m + 1) ≤ β * t :=
      (le_div_iff₀ np).mp (by linarith only [up])
    linarith only [h, hbt, before, hM, ht]
  · have d : ((β + 1 / 100000) * t) / (m + 1) ≤ (t : ℝ) := by
      rw [div_le_iff₀ np]
      linarith only [hbt, tp, mul_nonneg tp mp]
    linarith only [fup, d]
  · have d : β * t / (m + 1) + (t : ℝ) / 102400000 ≤
        ((β + 1 / 100000) * t) / (m + 1) := by
      field_simp
      linarith only [hM]
    linarith only [up, d, flo]

/-- Make the error term in line 1687 uniform over all 1023 steps. -/
lemma highError (ht : 10 ^ 16 ≤ (t : ℝ)) (hL : 10 ^ 11 ≤ L)
    (ha : 0 < a) (hA : (a : ℝ) ≤ 2 * t)
    (hgap : (t : ℝ) / 102400000 - 2 ≤ (a : ℝ) - v) :
    exp (-(((a : ℝ) - v) * t / (4 * a))) * (144 * exp (2 * a / L)) ≤ 1 / 8192 := by
  have lp : 0 < L := by linarith only [hL]
  have h₁ : ((a : ℝ) - v) / 8 ≤ ((a : ℝ) - v) * t / (4 * a) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have d : 0 ≤ (a : ℝ) - v := by linarith only [ht, hgap]
    linarith only [mul_le_mul_of_nonneg_right hA d]
  have h₂ : 2 * (a : ℝ) / L ≤ 4 * (t : ℝ) / 10 ^ 11 := by
    rw [div_le_div_iff₀ lp (by norm_num)]
    linarith only [hA, mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) t)]
  let d := ((a : ℝ) - v) * t / (4 * a) - 2 * a / L
  have big : 1179648 ≤ d := by
    unfold d
    linarith only [h₁, h₂, ht, hgap]
  calc
    _ = 144 * exp (-d) := by
      unfold d
      rw [neg_sub, sub_eq_add_neg (2 * (a : ℝ) / L), exp_add]
      ring
    _ ≤ _ := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith only [big, add_one_le_exp d]


/-- Paper, lines 1681–1689. A finite, uniform version of the improvement
from the auxiliary square-average bound. -/
theorem powerStep (hlev : ∀ i, 1 ≤ lev i) (heig : ∀ i, 0 ≤ eig i)
    (ht : 10 ^ 16 ≤ (t : ℝ)) (hL : 10 ^ 11 ≤ L)
    (hm : 1 ≤ m) (hM : m < 1024) (hb : 0 ≤ β) (hB : β ≤ 17 / 400)
    (hold : trace lev eig t m ≤ 3 / 2)
    (haux : trace lev eig (auxSize β m t) (m+1) ≤ 144 * exp (2 * auxSize β m t / L)) :
    trace lev eig (nextSize β m t) (m+1) ≤ 3 / 2 - 1 / 4096 := by
  obtain ⟨htv, step, hA, gap⟩ := rounding ht hM hb hB
  have hva : nextSize β m t ≤ auxSize β m t := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [gap, ht]
  have ht' : 0 < t := (Nat.cast_pos (α := ℝ)).mp (by linarith only [ht])
  have ha := ht'.trans_le (htv.trans hva)
  have short := shorten hlev heig hm hM.le htv hva ha (by linarith only [step, Nat.cast_nonneg (α := ℝ) t]) hold
  have err := highError ht hL ha hA gap
  have const : exp (-(1 / 1024)) ≤ 1024 / 1025 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp (1 / 1024)]
  have small := (mul_le_mul_of_nonneg_left haux
    (exp_pos (-(((auxSize β m t : ℝ) - nextSize β m t) * t / (4 * auxSize β m t)))).le).trans err
  linarith only [short, const, small]

/-- All powers 2 through 1024 improve the initial trace by an absolute amount.
The auxiliary trace estimates are the input from the square averages. -/
theorem powerBlock (hlev : ∀ i, 1 ≤ lev i) (heig : ∀ i, 0 ≤ eig i)
    (sizes : ℕ → ℕ) (ht : 10 ^ 16 ≤ (sizes 1 : ℝ)) (hL : 10 ^ 11 ≤ L)
    (hb : 0 ≤ β) (hB : β ≤ 17 / 400)
    (hs : ∀ r : ℕ, 1 ≤ r → r < 1024 → sizes (r+1) = nextSize β r (sizes r))
    (hinit : trace lev eig (sizes 1) 1 ≤ 3 / 2)
    (haux : ∀ r : ℕ, 1 ≤ r → r < 1024 →
      trace lev eig (auxSize β r (sizes r)) (r+1) ≤
        144 * exp (2 * auxSize β r (sizes r) / L))
    (hm : 2 ≤ m) (hM : m ≤ 1024) :
    trace lev eig (sizes m) m ≤ 3 / 2 - 1 / 4096 := by
  have go (r : ℕ) (hr : 1 ≤ r) (hR : r ≤ 1024) :
      10 ^ 16 ≤ (sizes r : ℝ) ∧ trace lev eig (sizes r) r ≤ 3 / 2 ∧
        (2 ≤ r → trace lev eig (sizes r) r ≤ 3 / 2 - 1 / 4096) := by
    induction r, hr using Nat.le_induction with
    | base => exact ⟨ht, hinit, fun h => by omega⟩
    | succ r hr ih =>
      obtain ⟨big, old, _⟩ := ih (by omega)
      have step := powerStep hlev heig big hL hr hR hb hB old (haux r hr hR)
      have up := (rounding big hR hb hB).1
      rw [hs r hr hR]
      exact ⟨big.trans (Nat.cast_le.mpr up), step.trans (by norm_num), fun _ => step⟩
  exact (go m (by omega) hM).2.2 hm


section Auxiliary

variable {n ρ p z : ℝ} {s : ℕ}

/-- The two possible exceptional terms in the estimate of twisted traces,
paper, line 1669. -/
def envelope (n ρ x p : ℝ) (a j h : ℕ) : ℝ :=
  1 + n ^ (ρ * j - 249 / 500 * x * h) + p * n ^ ((a : ℝ) - 249 / 500 * x * h)

/-- The floor in h₀ loses less than m+1 after clearing denominators. This
bound works for both the original and the enlarged range of ρ, line 2153. -/
lemma saving (ht : 10 ^ 16 ≤ (t : ℝ)) (hm : m < 1024)
    (hr : 0 ≤ ρ) (hR : ρ ≤ 573 / 1000) (hx : 21 / 2000 ≤ x)
    (hb0 : 0 ≤ β) (hb : ρ * β ≤ 497 / 1000 * x) :
    ρ * ((auxSize β m t - t : ℕ) : ℝ) ≤
      249 / 500 * x * ((auxSize β m t / (m + 1) : ℕ) : ℝ) := by
  let a := auxSize β m t
  let j := a - t
  let h := a / (m + 1)
  have tp := Nat.cast_nonneg (α := ℝ) t
  have xp : 0 ≤ x := by linarith only [hx]
  have mp : 0 < (m : ℝ) + 1 := by positivity
  have hM : (m : ℝ) + 1 ≤ 1024 := by exact_mod_cast (show m + 1 ≤ 1024 by omega)
  have ta : t ≤ a := Nat.le_add_right _ _
  have th : t ≤ (m + 1) * h + (m + 1) := by
    have e : (m+1) * h + a % (m+1) = a := Nat.div_add_mod a (m + 1)
    have f := Nat.mod_lt a (show 0 < m + 1 by omega)
    omega
  have th' : (t : ℝ) ≤ (m + 1 : ℝ) * h + (m + 1 : ℝ) := by exact_mod_cast th
  have lo : 9999 / 10000 * (t : ℝ) ≤ (m + 1 : ℝ) * h := by
    linarith only [ht, th', hM]
  have ub : (j : ℝ) * (m + 1 : ℝ) ≤ (β + 1 / 100000) * t := by
    apply (le_div_iff₀ mp).mp
    simp only [j, a, auxSize, Nat.add_sub_cancel_left]
    exact Nat.floor_le (by positivity)
  have hcoef : ρ * (β + 1 / 100000) ≤ 311 / 625 * x := by
    linarith only [hb, hx, hR]
  apply le_of_mul_le_mul_right _ mp
  change ρ * (j : ℝ) * _ ≤ 249 / 500 * x * (h : ℝ) * _
  linarith only [mul_le_mul_of_nonneg_left ub hr, mul_le_mul_of_nonneg_left lo xp,
    mul_le_mul_of_nonneg_right hcoef tp, mul_nonneg xp tp]

/-- Evaluate D at the actual auxiliary size and h₀. -/
lemma envelope_le_three (ht : 10 ^ 16 ≤ (t : ℝ)) (hm : m < 1024)
    (hn : 1 ≤ n) (hr : 0 ≤ ρ) (hR : ρ ≤ 573 / 1000) (hx : 21 / 2000 ≤ x)
    (hb0 : 0 ≤ β) (hb : ρ * β ≤ 497 / 1000 * x)
    (ha : (auxSize β m t : ℝ) ≤ 1319 / 1000 * s)
    (hp : p ≤ n ^ (-(33 / 25 * (s : ℝ)))) :
    envelope n ρ x p (auxSize β m t) (auxSize β m t - t)
      (auxSize β m t / (m + 1)) ≤ 3 := by
  have xp : 0 ≤ x := by linarith only [hx]
  have np : 0 < n := by linarith only [hn]
  have fst := Real.rpow_le_one_of_one_le_of_nonpos hn
    (sub_nonpos.mpr (saving ht hm hr hR hx hb0 hb))
  have snd : p * n ^ ((auxSize β m t : ℝ) -
      249 / 500 * x * ((auxSize β m t / (m + 1) : ℕ) : ℝ)) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    rw [← Real.rpow_add np]
    apply Real.rpow_le_one_of_one_le_of_nonpos hn
    linarith only [ha, Nat.cast_nonneg (α := ℝ) s, mul_nonneg xp
      (Nat.cast_nonneg (α := ℝ) (auxSize β m t / (m + 1)))]
  unfold envelope
  linarith only [fst,snd]

/-- The power (m+1)/m is at most two. We apply that comparison to the
upper bound on Z, which is at least one, even if Z itself is smaller. -/
lemma squareCost (hm : 1 ≤ m) (hl : 0 ≤ L) (hz : 0 ≤ z)
    (hub : z ≤ 12 * exp (a / L)) :
    z ^ (1 + 1 / (m : ℝ)) ≤ 144 * exp (2 * a / L) := by
  have mp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have e : 1 + 1 / (m : ℝ) ≤ 2 := by
    have h := (div_le_one (show 0 < (m : ℝ) by positivity)).mpr mp
    linarith only [h]
  have b : 1 ≤ 12 * exp (a / L) := by
    linarith only [one_le_exp (show 0 ≤ (a : ℝ) / L by positivity)]
  apply (Real.rpow_le_rpow hz hub (by positivity)).trans
  apply (Real.rpow_le_rpow_of_exponent_le b e).trans
  rw [Real.rpow_two, show 2 * (a : ℝ) / L = a / L + a / L by ring, exp_add]
  exact le_of_eq (by ring)

end Auxiliary


section SquareAverage

/-- The finite AM–GM inequality in the form used here. This is the
specialisation of Shared.LinearAlgebra.Means to the disjoint copies. -/
private lemma prodAverage (f : Fin (m+1) → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ ((∑ i, f i) / (m + 1 : ℝ)) ^ (m+1) := by
  have nz : m + 1 ≠ 0 := by omega
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => ((m+1 : ℕ) : ℝ)⁻¹)
    f (fun i _ => by positivity) (by simp [sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity)) (fun i _ => hf i)
  rw [Real.finsetProd_rpow univ f (fun i _ => hf i), ← mul_sum, inv_mul_eq_div] at h
  have p : 0 ≤ ∏ i, f i := prod_nonneg fun i _ => hf i
  have e := (Real.rpow_inv_natCast_pow p nz).symm.trans_le
    (pow_le_pow_left₀ (Real.rpow_nonneg p _) h (m+1))
  simpa only [Nat.cast_add, Nat.cast_one] using e

/-- A finite form of the square-average estimate, paper, lines 473–477.
Each column corresponds to one disjoint copy of the group. Each row
corresponds to one summand in the decomposition of an eigenspace. -/
theorem sumPowers (hm : 1 ≤ m) {y : ι → ℝ} {c : ι → Fin (m+1) → ℝ} {Z : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hc : ∀ i f, 0 ≤ c i f)
    (hrow : ∀ i, y i ^ m = ∏ f, c i f) (hcol : ∀ f, ∑ i, c i f ≤ Z) :
    ∑ i, y i ≤ Z ^ (1 + 1 / (m : ℝ)) := by
  let avg (i : ι) := (∑ f, c i f) / (m + 1 : ℝ)
  have mp : 0 < (m : ℝ) := by positivity
  have avgn (i : ι) : 0 ≤ avg i :=
    div_nonneg (sum_nonneg fun j _ => hc i j) (by positivity)
  have total : ∑ i, avg i ≤ Z := by
    unfold avg
    rw [← sum_div, sum_comm, div_le_iff₀ (by positivity)]
    apply (sum_le_sum (fun f (_ : f ∈ (univ : Finset (Fin (m+1)))) => hcol f)).trans_eq
    simp [mul_comm]
  have zp : 0 ≤ Z := (sum_nonneg fun i _ => avgn i).trans total
  have each (i : ι) (_ : i ∈ (univ : Finset ι)) : y i ≤ avg i * Z ^ (1 / (m : ℝ)) := by
    have localBound : avg i ≤ Z :=
      (single_le_sum (f := avg) (fun j _ => avgn j) (mem_univ i)).trans total
    apply (pow_le_pow_iff_left₀ (hy i) (mul_nonneg (avgn i)
      (Real.rpow_nonneg zp _)) (show m ≠ 0 by omega)).mp
    rw [hrow, mul_pow, one_div, Real.rpow_inv_natCast_pow zp (by omega : m ≠ 0)]
    apply (prodAverage _ (hc i)).trans
    change avg i ^ (m+1) ≤ _
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left localBound (pow_nonneg (avgn i) _)
  apply (sum_le_sum each).trans
  rw [← sum_mul, Real.rpow_one_add' zp (by positivity : 1 + 1 / (m : ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_right total (by positivity)

/-- In a tensor summand of dimension P the number of constituents on a
factor of dimension d is P/d. No assumption about the concentration of
the eigenvalues is needed. -/
theorem squareAverage (hm : 1 ≤ m) (w : ι → ℝ) (d : ι → Fin (m+1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i f, 0 < d i f) {Z : ℝ}
    (hZ : ∀ f, ∑ i, w i ^ m * ((∏ j, d i j) / d i f) ≤ Z) :
    ∑ i, w i ^ (m+1) * (∏ j, d i j) ≤ Z ^ (1 + 1 / (m : ℝ)) := by
  have P (i : ι) : 0 < ∏ j, d i j := prod_pos fun j _ => hd i j
  refine sumPowers hm (fun i => mul_nonneg (pow_nonneg (hw i) _) (P i).le)
    (fun i f => mul_nonneg (pow_nonneg (hw i) _) (div_nonneg (P i).le (hd i f).le)) ?_ hZ
  intro i
  rw [prod_mul_distrib, prod_const, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, mul_comm (m+1) m,
    pow_succ (∏ j, d i j), mul_div_cancel_right₀ _ (P i).ne']

end SquareAverage

end Six.WalkPower
end
end

section
/- Six/BlockCap.lean -/
/-!
# The four tuple-size caps

The strict bounds of paper.tex, lines 2741–2777 and 2810–2832, follow by
summing the midpoint estimate for the reciprocals. This avoids expanding
the 131072-term upper limit in the first row.
-/

namespace Six.BlockCap

open Real Six.BlockRound Six.BlockNext
noncomputable section

private theorem midpoint_step {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + 1) ≤ log (x + 1 + 1/2) - log (x + 1/2) := by
  have hp : 0 < x + 1/2 := by positivity
  rw [← Real.log_div (by positivity) hp.ne',
    show (x + 1 + 1/2) / (x + 1/2) = 1 + 1 / (x + 1/2) by field_simp; ring]
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity))
  exact le_of_eq (by field_simp; ring)

theorem midpoint {u v : ℕ} (huv : u ≤ v) :
    H u v ≤ log (((v : ℝ) + 1/2) / ((u : ℝ) + 1/2)) := by
  rw [Real.log_div (by positivity) (by positivity)]
  unfold H
  induction huv with
  | refl => simp
  | @step j huj ih =>
    rw [Finset.sum_Ioc_succ_top huj, Nat.cast_succ]
    linarith only [ih, midpoint_step (Nat.cast_nonneg (α := ℝ) j)]

private theorem upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + (x / y - 1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith only [h]

private theorem lower {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    log y + 2 * (x/y - 1) / (x/y - 1 + 2) ≤ log x := by
  have h := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr ((one_le_div hy).mpr hyx))
  rw [show 1 + (x/y - 1) = x/y by ring,
    Real.log_div (hy.trans_le hyx).ne' hy.ne'] at h
  linarith only [h]

def harmUpper : Fin 4 → ℝ := ![6.92759, 2.75817, 2.02798, 1.694630]
def scaleLower : Fin 4 → ℝ := ![3.47258, 1.39624, 1.06471, 0.936092]

theorem harmonic_le (i : Fin 4) : H (d i) (M i) ≤ harmUpper i := by
  refine (midpoint (d_lt_M i).le).trans ?_
  fin_cases i <;> norm_num [M, d, harmUpper]
  · apply (upper (y := 2^10) (by norm_num) (by norm_num)).trans
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · apply (upper (y := 2^4) (by norm_num) (by norm_num)).trans
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · apply (upper (y := 2^3) (by norm_num) (by norm_num)).trans
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · apply (upper (y := 3^3 / 5) (by norm_num) (by norm_num)).trans
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
    linarith only [Real.log_three_lt_d9, Real.log_five_gt_d9]

theorem log_S_lower (i : Fin 4) : scaleLower i ≤ log (S i) := by
  fin_cases i <;> norm_num [S, scaleLower]
  · refine le_trans ?_ (lower (y := 2^5) (by norm_num) (by norm_num))
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  · refine le_trans ?_ (lower (y := 2^2) (by norm_num) (by norm_num))
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  · refine le_trans ?_ (lower (y := 2^3 * 3^2 / 5^2) (by norm_num) (by norm_num))
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  · refine le_trans ?_ (lower (y := 5 / 2) (by norm_num) (by norm_num))
    rw [Real.log_div (by norm_num) (by norm_num)]
    norm_num
    linarith only [Real.log_five_gt_d9, Real.log_two_lt_d9]

/-- The auxiliary tuples have a strict margin at every row of the table. -/
theorem auxiliary_cap (i : Fin 4) :
    Real.exp ((B i + 0.000003) * H (d i) (M i)) < nu i := by
  have hn : 1 ≤ nu i := by fin_cases i <;> norm_num [nu]
  apply (Real.lt_log_iff_exp_lt (zero_lt_one.trans_le hn)).mp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (harmonic_le i)
    (add_nonneg (B_pos i).le (by norm_num))) ?_
  refine lt_of_lt_of_le ?_ (lower zero_lt_one hn)
  fin_cases i <;> norm_num [B, harmUpper, nu]

/-- The multiplicative tuple-size cost of a full block fits the radius exponent. -/
theorem G_lt (i : Fin 4) :
    G (d i) (M i) (B i) < (S i) ^ (a i) := by
  refine lt_of_le_of_lt (G_le_exp _ _ (B_pos i).le) ?_
  rw [Real.rpow_def_of_pos (S_pos i), Real.exp_lt_exp]
  have ha : 0 ≤ a i := by fin_cases i <;> norm_num [a]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (harmonic_le i) (B_pos i).le) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (log_S_lower i) ha)
  fin_cases i <;> norm_num [B, harmUpper, a, scaleLower]

end
end Six.BlockCap
end
