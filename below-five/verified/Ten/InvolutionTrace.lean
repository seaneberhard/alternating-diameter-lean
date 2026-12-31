import Ten.Fibre
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The involution estimate for a permutation trace

This is Lemma 7.4 in the form of a statement about any finite action.
Take X to be the ordered tuples of distinct letters. The law need not be
symmetric, uniform, or central. The expectations are written as double
sums, so the increment has law inverse(P) * P.
-/
open Finset
open scoped Classical
noncomputable section
namespace Ten.Involution
variable {G X : Type*} [Group G] [Fintype G] [Fintype X]

def box (f : G → X) (y : X) := univ.filter (fun u => f u = y)
def cosetBound (w : G → ℝ) (A : ℝ) : Prop :=
  ∀ (x : G) (H : Subgroup G), (∀ a ∈ H, a^2 = 1) →
    (∀ a ∈ H, ∀ b ∈ H, Commute a b) →
    (∑ y : G with x⁻¹*y ∈ H, w y) ≤ A

variable (w : G → ℝ) (hw : ∀ u, 0 ≤ w u) (total : ∑ u, w u = 1)
    {A : ℝ} (ha : 0 ≤ A) (cap : cosetBound w A) (k : ℕ) (size : Fintype.card G < 2^k)

include hw cap in
theorem restrict_cap (S : Finset G) : Cap w S A := by
  intro x H elem
  refine le_trans ?_ (cap x elem.subgroup elem.elementary.1 elem.elementary.2)
  apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => hw y)
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩

include hw total ha cap size in
theorem collision (f : G → X) :
    (∑ u, w u * mass w (box f (f u))) ≤ 2*A + 4*((k:ℝ)+1) *
      ∑ u, w u * bad w (box f (f u)) u := by
  have full : ∑ y, mass w (box f y) = 1 := (sum_fiberwise univ f w).trans total
  have same : (∑ u, w u * mass w (box f (f u))) =
      ∑ y, (mass w (box f y)) ^ 2 := by
    rw [← sum_fiberwise univ f]
    apply sum_congr rfl
    intro y _
    rw [pow_two, mass, sum_mul]
    apply sum_congr rfl
    intro u hu
    rw [(mem_filter.mp hu).2]
    rfl
  have fail : (∑ u, w u * bad w (box f (f u)) u) = ∑ y, pairs w (box f y) := by
    rw [← sum_fiberwise univ f]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro u hu
    rw [(mem_filter.mp hu).2]
  rw [same, fail]
  have h := sum_le_sum (s := (univ : Finset X)) (fun y _ =>
    fibre w (box f y) hw ha (restrict_cap w hw cap _) k size)
  rwa [sum_add_distrib, ← mul_sum, ← mul_sum, full, mul_one] at h

variable [MulAction G X]
def fixedCount (X : Type*) [Fintype X] [MulAction G X] (a : G) : ℕ :=
  (univ.filter fun x : X => a • x = x).card

omit [Fintype G] [Fintype X] in
lemma eq_iff (u v : G) (x : X) : v • x = u • x ↔ (u⁻¹*v) • x = x := by
  rw [mul_smul,inv_smul_eq_iff]

theorem reindex (f : G → G → ℝ) :
    (∑ x : X, ∑ u, w u * ∑ v ∈ box (fun g : G => g • x) (u • x), f u v) =
    ∑ u, w u * ∑ v, f u v * fixedCount X (u⁻¹*v) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← mul_sum]
  apply congrArg
  simp only [box, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp only [eq_iff, ← sum_filter, sum_const, nsmul_eq_mul, fixedCount]
  ring

include hw total ha cap size in
theorem trace (X : Type*) [Fintype X] [MulAction G X] :
    (∑ u, w u * ∑ v, w v * fixedCount X (u⁻¹*v)) ≤
      2 * Fintype.card X * A + 4 * ((k:ℝ)+1) *
      ∑ u, w u * ∑ v, (if (u⁻¹*v)^2 ≠ 1 then w v else 0) * fixedCount X (u⁻¹*v) := by
  have h := sum_le_sum (s := (univ : Finset X)) (fun x _ =>
    collision w hw total ha cap k size (fun u : G => u • x))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at h
  rw [← reindex w (fun _ v => w v),
    ← reindex w (fun u v => if (u⁻¹*v)^2 ≠ 1 then w v else 0)]
  rw [show 2 * (Fintype.card X:ℝ) * A = (Fintype.card X:ℝ) * (2*A) by ring]
  simp only [bad, mass, sum_filter, good_square] at h
  exact h

end Ten.Involution
end
#print axioms Ten.Involution.trace
