import Mathlib.Analysis.LocallyConvex.Separation

namespace Diameter250.Faster.Independent.MiniSep

theorem separate {I : Type} [Fintype I] [Nonempty I] {T : Set (I → ℝ)} {c : ℝ}
    (hne : T.Nonempty) (ht : Convex ℝ T)
    (hd : Disjoint {x : I → ℝ | ∀ i, x i < c} T) :
    ∃ l : (I → ℝ) →ₗ[ℝ] ℝ, l ≠ 0 ∧ ∀ x : I → ℝ, (∀ i, x i < c) → ∀ y ∈ T, l x ≤ l y := by
  have hc : Convex ℝ {x : I → ℝ | ∀ i, x i < c} := by
    intro x hx y hy a b ha hb hab i
    exact (convex_Iio (𝕜 := ℝ) c) (show x i ∈ Set.Iio c from hx i)
      (show y i ∈ Set.Iio c from hy i) ha hb hab
  have ho : IsOpen {x : I → ℝ | ∀ i, x i < c} := by
    rw [Set.ofPred_forall (fun (i : I) (x : I → ℝ) => x i < c)]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  obtain ⟨f, u, hf, hg⟩ := geometric_hahn_banach_open hc ho ht hd
  refine ⟨f.toLinearMap, ?_, fun x hx y hy => (hf x hx).le.trans (hg y hy)⟩
  intro hzero
  obtain ⟨y, hy⟩ := hne
  have hlt : f.toLinearMap (fun _ => c - 1) < f.toLinearMap y :=
    (hf (fun _ => c - 1) (fun _ => sub_one_lt c)).trans_le (hg y hy)
  rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply] at hlt
  exact (lt_irrefl _) hlt


end Diameter250.Faster.Independent.MiniSep
