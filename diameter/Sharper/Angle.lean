import Shared.Probability.Expectation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Good prefixes in "From a fixed degree to the collision test".

For one fixed prefix P take X to be its complement. Divide each row direction
by √|X| to use counting norms, leaving every normalised inner product unchanged.
For the draw h let t h x be the scaled target direction at hP, evaluated at hx.
In a joint draw o = (v,D,b,b'), put L o = bv and R o = b'v. The restriction
σ o of (R o)⁻¹ (L o) to X is a permutation. The equality of the two image
prefixes gives exactly the common-target identity below. Zero target rows are
allowed. The proof only needs a bound on the sum of the two marginal measures
and a bound on the energy of this particular direction. The incidence estimate
also permits some missing off-diagonal transitions at every source and target.
-/

noncomputable section
open Finset

namespace Diameter250.Faster.Independent.Angle

variable {X H Ω : Type*} [Fintype X] [Fintype H] [Fintype Ω]

def defect (w t : X → ℝ) : ℝ := 1 - ∑ x, w x * t x

theorem distance_le (w t : X → ℝ) (hw : ∑ x, w x ^ 2 = 1)
    (ht : ∑ x, t x ^ 2 ≤ 1) :
    ∑ x, (w x - t x)^2 ≤ 2 * defect w t := by
  calc
    _ = (∑ x, w x ^ 2) + (∑ x, t x ^ 2) - 2 * ∑ x, w x * t x := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ _ := by unfold defect; linarith only [hw, ht]

theorem defect_nonneg (w t : X → ℝ) (hw : ∑ x, w x ^ 2 = 1)
    (ht : ∑ x, t x ^ 2 ≤ 1) : 0 ≤ defect w t := by
  have hp : 0 ≤ ∑ x, (w x - t x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hp, distance_le w t hw ht]

theorem common_target (w u v : X → ℝ) (σ : Equiv.Perm X)
    (hw : ∑ x, w x ^ 2 = 1) (hu : ∑ x, u x ^ 2 ≤ 1) (hv : ∑ x, v x ^ 2 ≤ 1)
    (hs : ∀ x, u x = v (σ x)) :
    ∑ x, (w x - w (σ x)) ^ 2 ≤ 4 * (defect w u + defect w v) := by
  calc
    _ ≤ ∑ x, 2 * ((w x - u x)^2 + (w (σ x) - v (σ x))^2) := by
      refine sum_le_sum fun x _ => ?_
      rw [hs x]
      linarith only [sq_nonneg (w x + w (σ x) - 2 * v (σ x))]
    _ = 2 * ((∑ x, (w x - u x)^2) + ∑ x, (w x - v x)^2) := by
      rw [← mul_sum, sum_add_distrib, Equiv.sum_comp σ (fun x => (w x - v x)^2)]
    _ ≤ _ := by linarith only [distance_le w u hw hu, distance_le w v hw hv]

/-- The endpoint bound allows subcouplings with unequal marginals. -/
def Endpoints (C : Ω → ℝ) (L R : Ω → H) (μ : H → ℝ) (b : ℝ) : Prop :=
  ∀ f : H → ℝ, (∀ h, 0 ≤ f h) →
    ∑ o, C o * (f (L o) + f (R o)) ≤ b * ∑ h, μ h * f h

theorem endpoints_of_marginals (C : Ω → ℝ) (L R : Ω → H) (μ : H → ℝ)
    (hl : ∀ f : H → ℝ, ∑ o, C o * f (L o) = ∑ h, μ h * f h)
    (hr : ∀ f : H → ℝ, ∑ o, C o * f (R o) = ∑ h, μ h * f h) :
    Endpoints C L R μ 2 := by
  intro f _
  simp only [mul_add, sum_add_distrib, hl f, hr f, two_mul, le_refl]

/-- A lower bound on just this row's energy suffices. -/
theorem defect_of_energy
    (w : X → ℝ) (t : H → X → ℝ) (C : Ω → ℝ) (L R : Ω → H) (μ : H → ℝ)
    (σ : Ω → Equiv.Perm X) {b d : ℝ}
    (hw : ∑ x, w x ^ 2 = 1) (ht : ∀ h, ∑ x, t h x ^ 2 ≤ 1)
    (hc : ∀ o, 0 ≤ C o) (hm : Endpoints C L R μ b)
    (hs : ∀ o, C o ≠ 0 → ∀ x, t (L o) x = t (R o) (σ o x))
    (hd : 2 * d ≤ ∑ o, C o * ∑ x, (w x - w (σ o x))^2) :
    d ≤ 2 * b * ∑ h, μ h * defect w (t h) := by
  let f := fun h => defect w (t h)
  have a := hm f (fun h => defect_nonneg w (t h) hw (ht h))
  have e : 2 * d ≤ 4 * ∑ o, C o * (f (L o) + f (R o)) := by
    apply hd.trans
    rw [mul_sum]
    refine sum_le_sum fun o _ => ?_
    by_cases h : C o = 0
    · simp [h]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (common_target w _ _ (σ o) hw (ht (L o)) (ht (R o)) (hs o h)) (hc o)
  change d ≤ 2 * b * ∑ h, μ h * f h
  linarith only [a, e]

theorem centred_energy (w : X → ℝ) (hw : ∑ x, w x ^ 2 = 1)
    (hz : ∑ x, w x = 0) :
    (∑ x, ∑ y, (w x - w y)^2) = 2 * (Fintype.card X : ℝ) := by
  have eq (x : X) : (∑ y, (w x - w y)^2) =
      (Fintype.card X : ℝ) * w x ^ 2 + 1 := by
    calc
      _ = (∑ _y : X, w x^2) + (∑ y, w y^2) - 2 * w x * ∑ y, w y := by
        rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by simp [hw, hz]
  simp_rw [eq]
  rw [sum_add_distrib, ← mul_sum, hw]
  simp [two_mul]

/-- Incidence of the missing edges controls their quadratic form. -/
theorem loss_energy (w : X → ℝ) (hw : ∑ x, w x ^ 2 = 1)
    (e : X → X → ℝ) {κ : ℝ} (he : ∀ x y, 0 ≤ e x y)
    (hk : ∀ x, (∑ y, e x y) + (∑ y, e y x) ≤ κ) :
    ∑ x, ∑ y, e x y * (w x - w y)^2 ≤ 2 * κ := by
  calc
    _ ≤ ∑ x, ∑ y, (2 * e x y * w x^2 + 2 * e x y * w y^2) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      linarith only [mul_nonneg (he x y) (sq_nonneg (w x + w y))]
    _ = ∑ x, 2 * ((∑ y, e x y) + (∑ y, e y x)) * w x^2 := by
      simp only [sum_add_distrib, mul_add, add_mul, mul_sum, sum_mul]
      rw [sum_comm (f := fun x y => 2 * e x y * w y^2)]
    _ ≤ ∑ x, (2 * κ) * w x^2 := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith only [hk x]
    _ = _ := by rw [← mul_sum, hw, mul_one]

variable [DecidableEq X]

def transition (C : Ω → ℝ) (σ : Ω → Equiv.Perm X) (x y : X) : ℝ :=
  ∑ o, if σ o x = y then C o else 0

theorem transition_energy (w : X → ℝ) (C : Ω → ℝ) (σ : Ω → Equiv.Perm X) :
    (∑ x, ∑ y, transition C σ x y * (w x - w y)^2) =
      ∑ o, C o * ∑ x, (w x - w (σ o x))^2 := by
  simp only [transition, sum_mul, mul_sum]
  rw [sum_comm (f := fun o x => C o * (w x - w (σ o x))^2)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp [ite_mul]

theorem minorisation_energy
    (w : X → ℝ) (C : Ω → ℝ) (σ : Ω → Equiv.Perm X)
    (hw : ∑ x, w x ^ 2 = 1) (hz : ∑ x, w x = 0)
    (e : X → X → ℝ) {a κ : ℝ} (he : ∀ x y, 0 ≤ e x y)
    (hk : ∀ x, (∑ y, e x y) + (∑ y, e y x) ≤ κ)
    (ha : ∀ x y, x ≠ y → a ≤ transition C σ x y + e x y) :
    2 * (a * Fintype.card X - κ) ≤ ∑ o, C o * ∑ x, (w x - w (σ o x))^2 := by
  have h : a * (∑ x, ∑ y, (w x - w y)^2) ≤
      (∑ x, ∑ y, transition C σ x y * (w x - w y)^2) +
      (∑ x, ∑ y, e x y * (w x - w y)^2) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases h : x = y
    · simp [h]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (ha x y h) (sq_nonneg _)
  rw [centred_energy w hw hz, transition_energy] at h
  linarith only [h, loss_energy w hw e he hk]

/-- In the checkout's probability notation, only the two pushforwards
and the common target on the joint support are needed. -/
theorem forward_defect
    (w : X → ℝ) (t : H → X → ℝ) (π : Law Ω) (L R : Ω → H) (μ : Law H)
    (σ : Ω → Equiv.Perm X)
    (hw : ∑ x, w x ^ 2 = 1) (hz : ∑ x, w x = 0) (ht : ∀ h, ∑ x, t h x ^ 2 ≤ 1)
    (hl : π.map L = μ) (hr : π.map R = μ)
    (hs : ∀ o ∈ π.support, ∀ x, t (L o) x = t (R o) (σ o x))
    (e : X → X → ℝ) {a κ : ℝ} (he : ∀ x y, 0 ≤ e x y)
    (hk : ∀ x, (∑ y, e x y) + (∑ y, e y x) ≤ κ)
    (ha : ∀ x y, x ≠ y → a ≤ π.pr (fun o => σ o x = y) + e x y) :
    (a * Fintype.card X - κ) / 4 ≤ μ.ex (fun h => defect w (t h)) := by
  have hm : Endpoints π.mass L R μ.mass 2 := by
    refine endpoints_of_marginals _ _ _ _ (fun f => ?_) (fun f => ?_)
    · rw [← μ.ex_eq_sum_mass f, ← hl, Law.ex_map, Law.ex_eq_sum_mass]
    · rw [← μ.ex_eq_sum_mass f, ← hr, Law.ex_map, Law.ex_eq_sum_mass]
  have ha' (x y : X) (h : x ≠ y) : a ≤ transition π.mass σ x y + e x y := by
    simpa only [Law.pr_eq, Law.ex_eq_sum_mass, mul_ite, mul_one, mul_zero, transition]
      using ha x y h
  have h := defect_of_energy w t π.mass L R μ.mass σ hw ht π.mass_nonneg hm
    (fun o ho => hs o (Law.mem_support.mpr ho))
    (minorisation_energy w π.mass σ hw hz e he hk ha')
  rw [Law.ex_eq_sum_mass]
  linarith only [h]

/-- The actual walk W need only contain a quarter of the forward law μ.
For an atom h the remaining mass contributes nonnegative angular defect. -/
theorem good_row
    (w : X → ℝ) (t : H → X → ℝ) (π : Law Ω) (L R : Ω → H) (μ W : Law H)
    (σ : Ω → Equiv.Perm X) {n : ℝ} (hn : 0 < n) (hX : n ≤ 2 * (Fintype.card X : ℝ))
    (hw : ∑ x, w x ^ 2 = 1) (hz : ∑ x, w x = 0) (ht : ∀ h, ∑ x, t h x ^ 2 ≤ 1)
    (hl : π.map L = μ) (hr : π.map R = μ)
    (hs : ∀ o ∈ π.support, ∀ x, t (L o) x = t (R o) (σ o x))
    (ha : ∀ x y, x ≠ y → 1 / (7 * n) ≤ π.pr (fun o => σ o x = y))
    (hq : ∀ h, μ.mass h ≤ 4 * W.mass h) :
    1 / 224 ≤ W.ex (fun h => defect w (t h)) := by
  have h := forward_defect w t π L R μ σ hw hz ht hl hr hs (fun _ _ => 0)
    (a := 1 / (7*n)) (κ := 0) (fun _ _ => le_rfl) (by simp)
    (fun x y hxy => by simpa using ha x y hxy)
  have m : 1 / 14 ≤ 1 / (7 * n) * (Fintype.card X : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (by linarith only [hn] : 0 < 7 * n)).mpr
    linarith only [hX]
  have q : μ.ex (fun h => defect w (t h)) ≤ 4 * W.ex (fun h => defect w (t h)) := by
    rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hq i) (defect_nonneg w (t i) hw (ht i))
  linarith only [h,m,q]


end Diameter250.Faster.Independent.Angle
end
