import Improved.Seed

/-! A uniform bound on diameter and word length for a positive real exponent. -/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN Vtlean.FiniteSimple
namespace Diameter250.Faster

def RealBound (a : ℝ) : Prop :=
  ∃ C₀ : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
    ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (C₀:ℝ) * (n:ℝ)^a ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ (w.length : ℝ) ≤ (C₀:ℝ) * (n:ℝ)^a ∧ w.prod = g

theorem uniform_real {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ → diam S ≤ (n:ℝ)^a) : RealBound a := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let C₀ := (N+1)^(N+1)
  have hc : 1 ≤ C₀ := Nat.one_le_pow _ _ (by omega)
  refine ⟨C₀,?_⟩
  intro n S gen
  have radius : 0 ≤ (C₀:ℝ) * (n:ℝ)^a :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rcases subsingleton_or_nontrivial (A n) with trivialG | nt
  · refine ⟨?_,?_⟩
    · rw [SimpleGraph.diam_eq_zero.mpr (.inr trivialG),Nat.cast_zero]
      exact radius
    intro g
    exact ⟨[],by simp,by simpa only [List.length_nil,Nat.cast_zero] using radius,
      Subsingleton.elim _ _⟩
  have np : 0 < n := by
    by_contra! bad
    have : n = 0 := by omega
    subst n
    exact not_nontrivial (A 0) nt
  have hS : Subgroup.closure (S.toFinset : Set (A n)) = ⊤ := by
    simpa only [Set.coe_toFinset] using gen
  have d : diam S.toFinset ≤ (C₀:ℝ) * (n:ℝ)^a := by
    rcases le_or_gt N n with large | small
    · exact (hN n large hS).trans
        (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hc))
    have low : n^n ≤ C₀ :=
      (Nat.pow_le_pow_left (by omega : n ≤ N+1) n).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have low' : (n:ℝ)^n ≤ (C₀:ℝ) := by exact_mod_cast low
    exact (crude hS).trans (low'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow (Nat.one_le_cast.mpr np) ha.le)))
  refine ⟨?_,?_⟩
  · unfold diam at d
    simpa only [Set.coe_toFinset] using d
  intro g
  have m := (diam_le_iff hS radius).mp d g
  obtain ⟨w,p,l,r⟩ := (mem_ball_iff radius).mp m
  exact ⟨w,by simpa only [Set.mem_toFinset] using p,l,r⟩

end Diameter250.Faster
