import Improved.Renew

/-!
# A reusable input and conversion to a uniform word bound

The prefactor is quantified before both the degree and the generating set.
Even degree zero is included, since its group is trivial.
-/
noncomputable section
open Real Filter Babai Babai.Alt Vtlean.NonVN Vtlean.FiniteSimple
namespace Diameter250

def Seed (n : ℕ) (p : ℝ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ → diam S ≤ (n:ℝ)^16 * (n:ℝ)^p ∨ Level S ((n:ℝ)^p) (start n)

def Bound (c : ℕ) : Prop :=
  ∃ C₀ : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
    (SimpleGraph.mulCayley S).diam ≤ C₀ * n^c ∧
      ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
        (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ C₀ * n^c ∧ w.prod = g

theorem uniform_bound {c : ℕ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ → diam S ≤ (n:ℝ)^(c:ℝ)) : Bound c := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let C₀ := (N+1)^(N+1)
  have hc : 1 ≤ C₀ := Nat.one_le_pow _ _ (by omega)
  refine ⟨C₀,?_⟩
  intro n S gen
  rcases subsingleton_or_nontrivial (A n) with trivialG | nt
  · refine ⟨by rw [SimpleGraph.diam_eq_zero.mpr (.inr trivialG)]; omega,?_⟩
    intro g
    exact ⟨[],by simp,by simp,Subsingleton.elim _ _⟩
  have np : 0 < n := by
    by_contra! bad
    have : n = 0 := by omega
    subst n
    exact not_nontrivial (A 0) nt
  have hS : Subgroup.closure (S.toFinset : Set (A n)) = ⊤ := by
    simpa only [Set.coe_toFinset] using gen
  have d : diam S.toFinset ≤ (↑(C₀ * n^c) : ℝ) := by
    rcases le_or_gt N n with large|small
    · have a := hN n large hS
      rw [Real.rpow_natCast] at a
      exact a.trans (by rw [← Nat.cast_pow]; exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hc))
    apply (crude hS).trans
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    apply le_trans _ (Nat.le_mul_of_pos_right C₀ (pow_pos np c))
    exact (Nat.pow_le_pow_left (by omega : n ≤ N+1) n).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨?_,?_⟩
  · unfold diam at d
    simpa only [Set.coe_toFinset] using Nat.cast_le.mp d
  intro g
  have m := (diam_le_iff hS (Nat.cast_nonneg (α:=ℝ) (C₀ * n^c))).mp d g
  obtain ⟨w,p,l,r⟩ := (mem_ball_iff (Nat.cast_nonneg _)).mp m
  exact ⟨w,by simpa only [Set.mem_toFinset] using p,Nat.cast_le.mp l,r⟩

end Diameter250
