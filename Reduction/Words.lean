import Reduction.Input

/-!
# All generating subsets, allowing inverses

Supply the square estimate only in degrees at least five. The bounded
cases are handled by a direct counting bound.
-/

open Real Vtlean.NonVN Vtlean.FiniteSimple
namespace Babai
open Alt

theorem alternating_sets_from_square (c : ℝ) (hc : 0 < c)
    (growth : ∀ n ≥ 5, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ → GrowthAt S c 2) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ → (SimpleGraph.mulCayley S).diam ≤ n^C ∧
      ∀ g : alternatingGroup (Fin n),
        ∃ w : List (alternatingGroup (Fin n)),
          (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.length ≤ n^C ∧ w.prod = g := by
  classical
  obtain ⟨C,b⟩ := alternating_from_square c hc
  let D := max C 5
  refine ⟨D,?_⟩
  intro n S gen
  rcases subsingleton_or_nontrivial (A n) with hs|hn
  · rw [SimpleGraph.diam_eq_zero.mpr (.inr hs)]
    exact ⟨Nat.zero_le _,fun g => ⟨[],by simp,by simp,Subsingleton.elim _ _⟩⟩
  have h : Subgroup.closure (S.toFinset : Set (A n)) = ⊤ := by
    simpa only [Set.coe_toFinset] using gen
  have e : (SimpleGraph.mulCayley (S.toFinset : Set (A n))).diam ≤ n^D := by
    have nn : 0 < n := by
      by_contra! bad
      have : n = 0 := by omega
      subst n
      exact not_nontrivial (A 0) hn
    by_cases big : 5 ≤ n
    · exact (b n (by omega) _ h (growth n big _ h)).trans (Nat.pow_le_pow_right nn (le_max_left _ _))
    have bb := crude h
    rw [diam,← Nat.cast_pow] at bb
    exact (Nat.cast_le.mp bb).trans (Nat.pow_le_pow_right nn (by unfold D;omega))
  refine ⟨by simpa only [Set.coe_toFinset] using e,?_⟩
  intro g
  have m := (diam_le_iff h (Nat.cast_nonneg (α:=ℝ) (n^D))).mp (Nat.cast_le.mpr e) g
  obtain ⟨w,p,l,r⟩ := (mem_ball_iff (Nat.cast_nonneg _)).mp m
  exact ⟨w,by simpa only [Set.mem_toFinset] using p,Nat.cast_le.mp l,r⟩

end Babai
