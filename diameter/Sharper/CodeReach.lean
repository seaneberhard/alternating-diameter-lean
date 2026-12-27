import Five

/-! Symmetric choices of short transporters on ordered pairs for the coding lemma. -/
noncomputable section
open Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.CodeReach

/-- Choose one direction for each unordered pair of vertices, then use
the inverse word for the other direction. No extra radius is needed. -/
theorem exists_transport {n : ℕ} {S : Finset (A n)} (hn : 4 ≤ n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    ∃ h : Tuples n 2 → Tuples n 2 → A n,
      (∀ z w, h z w • z = w) ∧ (∀ z w, h w z = (h z w)⁻¹) ∧
      (∀ z w, h z w ∈ ball S ((n:ℝ)^2)) ∧ (∀ z, h z z = 1) := by
  classical
  have short (z w : Tuples n 2) : ∃ g ∈ ball S ((n:ℝ)^2), g • z = w := by
    have tr := transitive (n:=n) (k:=2) hn
    obtain ⟨g,hg⟩ := @MulAction.exists_smul_eq (A n) (Tuples n 2) _ tr z w
    obtain ⟨u,hu,he⟩ := fixed_transport gen 2 z g
    exact ⟨u,hu,he.trans hg⟩
  choose k hk move using short
  let e := Fintype.equivFin (Tuples n 2)
  let h (z w : Tuples n 2) : A n :=
    if e z < e w then k z w else if e w < e z then (k w z)⁻¹ else 1
  have diag (z : Tuples n 2) : h z z = 1 := by simp [h]
  refine ⟨h,?_,?_,?_,diag⟩
  · intro z w
    rcases lt_trichotomy (e z) (e w) with lt|eq|gt
    · simp only [h, ite_eq_left lt, move]
    · rw [e.injective eq, diag]
      exact one_smul (A n) w
    · simp only [h, ite_eq_right gt.not_gt, ite_eq_left gt]
      exact inv_smul_eq_iff.mpr (move w z).symm
  · intro z w
    rcases lt_trichotomy (e z) (e w) with lt|eq|gt
    · simp only [h, ite_eq_left lt, ite_eq_right lt.not_gt]
    · rw [e.injective eq, diag, inv_one]
    · simp only [h, ite_eq_left gt, ite_eq_right gt.not_gt, inv_inv]
  · intro z w
    unfold h
    split
    · exact hk z w
    · split
      · exact mem_ball_inv (hk w z)
      · exact one_ball _ _

end Diameter250.Faster.Independent.CodeReach
end
