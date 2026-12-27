import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Set.Finite.Lattice

namespace Diameter250.Faster.Independent.MiniPos

/-- A functional separating the strict lower orthant from a nonempty set
is positive. Its value on the constant one function normalises the bound. -/
theorem positive {I : Type} [Fintype I] [Nonempty I] {T : Set (I → ℝ)} {c : ℝ}
    (hne : T.Nonempty) (l : (I → ℝ) →ₗ[ℝ] ℝ) (hl : l ≠ 0)
    (sep : ∀ x : I → ℝ, (∀ i, x i < c) → ∀ y ∈ T, l x ≤ l y) :
    (∀ x, 0 ≤ x → 0 ≤ l x) ∧ 0 < l 1 ∧ ∀ y ∈ T, c * l 1 ≤ l y := by
  have nonneg : ∀ x, 0 ≤ x → 0 ≤ l x := by
    intro x hx
    refine le_of_not_gt fun hneg => ?_
    obtain ⟨y, hy⟩ := hne
    let d : I → ℝ := (c - 1) • (1 : I → ℝ)
    obtain ⟨t, ht⟩ := exists_gt (max 0 ((l y - l d) / (-l x)))
    obtain ⟨ht0, ht1⟩ := max_lt_iff.mp ht
    have hbound := sep (d - t • x) (by
      intro i
      simp only [d, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg ht0.le (hx i)))
        (sub_lt_self _ zero_lt_one)) y hy
    rw [map_sub, map_smul l t x, smul_eq_mul] at hbound
    have hgt := (div_lt_iff₀ (neg_pos.mpr hneg)).mp ht1
    rw [mul_neg, sub_lt_iff_lt_add, add_comm, ← sub_eq_add_neg] at hgt
    exact (not_lt_of_ge hbound) hgt
  have hpos : 0 < l 1 := by
    refine lt_of_le_of_ne (nonneg 1 (fun _ => zero_le_one)) fun hzero => hl ?_
    have upper (x : I → ℝ) : l x ≤ 0 := by
      obtain ⟨M, hM⟩ := (Set.finite_range x).bddAbove
      have h := nonneg (M • (1 : I → ℝ) - x) (by
        intro i
        simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        exact sub_nonneg.mpr (hM (Set.mem_range_self i)))
      rw [map_sub, map_smul, smul_eq_mul, ← hzero, mul_zero] at h
      exact sub_nonneg.mp h
    apply LinearMap.ext
    intro x
    have hn := upper (-x)
    rw [map_neg, neg_nonpos] at hn
    exact le_antisymm (upper x) hn
  refine ⟨nonneg, hpos, ?_⟩
  intro y hy
  apply (le_div_iff₀ hpos).mp
  refine le_of_forall_lt_imp_le_of_dense ?_
  intro r hr
  apply (le_div_iff₀ hpos).mpr
  have h := sep (r • (1 : I → ℝ)) (by simpa using fun _ : I => hr) y hy
  rwa [map_smul, smul_eq_mul] at h


end Diameter250.Faster.Independent.MiniPos
