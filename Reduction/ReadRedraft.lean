import Reduction.ReadInsertAssembly

/-! The statements on page 1, expressed as words in an arbitrary generating set. -/
open Vtlean.NonVN Vtlean.FiniteSimple
namespace Babai.Alt.Reading.Redraft

private theorem write_word {G : Type} [Group G] [Finite G] (M : ℕ)
    (diam : ∀ T : Finset G, Subgroup.closure (T : Set G) = ⊤ →
      (SimpleGraph.mulCayley (T : Set G)).diam ≤ M)
    (S : Set G) (gen : Subgroup.closure S = ⊤) (x : G) :
    ∃ w : List G, (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ w.length ≤ M ∧ w.prod = x := by
  classical
  rcases subsingleton_or_nontrivial G with hG | hG
  · exact ⟨[], by simp, Nat.zero_le _, hG.elim _ _⟩
  let T := S.toFinite.toFinset
  have eq : (T : Set G) = S := Set.Finite.coe_toFinset _
  have h : Subgroup.closure (T : Set G) = ⊤ := by rw [eq, gen]
  have H := (diam_le_iff h (Nat.cast_nonneg (α:=ℝ) M)).mp
    (Nat.cast_le.mpr (diam T h)) x
  obtain ⟨w,hw,hl,hx⟩ := (mem_ball_iff (Nat.cast_nonneg (α:=ℝ) M)).mp H
  refine ⟨w,?_,Nat.cast_le.mp hl,hx⟩
  intro g hg
  rw [← eq]
  exact hw g hg

/-- Theorem 1 and Corollary 2, with the same absolute exponent. -/
theorem short_words :
    ∃ C : ℕ, ∀ n ≥ 5,
      (∀ S : Set (alternatingGroup (Fin n)), Subgroup.closure S = ⊤ →
        ∀ x : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
          (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ w.length ≤ n^C ∧ w.prod = x) ∧
      (∀ T : Set (Equiv.Perm (Fin n)), Subgroup.closure T = ⊤ →
        ∀ x : Equiv.Perm (Fin n), ∃ w : List (Equiv.Perm (Fin n)),
          (∀ g ∈ w, g ∈ T ∨ g⁻¹ ∈ T) ∧ w.length ≤ 3*n^C+1 ∧ w.prod = x) := by
  obtain ⟨C,d⟩ := Insert.short_words_redraft
  exact ⟨C,fun n hn => ⟨write_word _ (d n hn).1,write_word _ (d n hn).2⟩⟩

#print axioms short_words
end Babai.Alt.Reading.Redraft
