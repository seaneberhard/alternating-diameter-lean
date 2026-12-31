import Reduction.Balls
import Mathlib.Tactic.Positivity

/-!
# Costs of a short series

The two alternatives agree with PowerGap/Witness.lean, StepAt.
Here we can forget the normality in SeriesAt. We only use the
coset decomposition in each layer.
-/
open Finset Real Subgroup Vtlean.NonVN
open scoped Classical
noncomputable section
namespace SeriesCost
variable {G : Type*} [Group G] {H K : Subgroup G} {A B : Finset G}
    {r R M : ℝ} {x g : G} {s t k : ℕ}

def Layer (B : Finset G) (H K : Subgroup G) : Prop :=
  (∀ x ∈ K, ∃ y ∈ B, y ∈ K ∧ y⁻¹*x ∈ H) ∨
  (∃ g ∈ B, g ∈ K ∧ ∀ x ∈ K, ∃ i : ℤ, (g^i)⁻¹*x ∈ H)

inductive Chain (B : Finset G) : Subgroup G → Prop
  | start : Chain B ⊥
  | step {H K : Subgroup G} (prev : Chain B H) (sub : H ≤ K)
      (w : Layer B H K) : Chain B K

theorem Layer.pick (a : Layer B H K) (strict : H < K) :
    ∃ g ∈ B, g ∈ K ∧ g ∉ H := by
  obtain ⟨x,hx,ne⟩ := IsConcreteLE.exists_of_lt strict
  by_contra! none
  apply ne
  rcases a with take|⟨g,hg,m,z⟩
  · obtain ⟨y,hy,h,e⟩ := take x hx
    simpa only [mul_inv_cancel_left] using H.mul_mem (none y hy h) e
  obtain ⟨i,h⟩ := z x hx
  simpa only [mul_inv_cancel_left] using H.mul_mem (H.zpow_mem (none g hg m) i) h

variable [Finite G]

theorem exponent (i : ℤ) (g : G) : ∃ j : ℕ, j < orderOf g ∧ g^j = g^i := by
  have h : g^i ∈ Subgroup.zpowers g := Subgroup.mem_zpowers_iff.mpr ⟨i,rfl⟩
  obtain ⟨j,hj,e⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp h)
  exact ⟨j,mem_range.mp hj,e⟩

theorem Layer.cover (a : Layer (ball A r) H K) (hr : 0 ≤ r) (hm : 1 ≤ M)
    (ord : ∀ g ∈ ball A r, (orderOf g:ℝ) ≤ M) (hx : x ∈ K) :
    ∃ y ∈ ball A (M*r), y⁻¹*x ∈ H := by
  rcases a with take|⟨g,hg,_,z⟩
  · obtain ⟨y,hy,_,e⟩ := take x hx
    exact ⟨y,ball_mono (le_mul_of_one_le_left hr hm) hy,e⟩
  obtain ⟨i,h⟩ := z x hx
  obtain ⟨j,hj,e⟩ := exponent i g
  have low : (j:ℝ) ≤ M := (Nat.cast_le.mpr hj.le).trans (ord g hg)
  refine ⟨g^i,?_,h⟩
  rw [←e]
  exact ball_mono (mul_le_mul_of_nonneg_right low hr) (mem_ball_pow hr hg)

#print axioms Layer.pick
#print axioms Layer.cover
end SeriesCost
end
