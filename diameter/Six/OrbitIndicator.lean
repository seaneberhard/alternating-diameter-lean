import Six.OrbitTensor

/-! Mean character of a square, paper.tex lines 474–479.
Young's orthogonal representations supply the real matrices. -/
noncomputable section
open Equiv Finset UnitaryRep Matrix

namespace Six.OrbitIndicator

variable {G W : Type} [Group G] [Fintype G] [Fintype W] [DecidableEq W]

def SquareGroup (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (A : UnitaryRep G W), A.IsIrreducible →
    ∑ g, A.character (g^2) = (Fintype.card G:ℂ)

theorem orthogonal (A : UnitaryRep G W) (irr : A.IsIrreducible)
    (real : ∀ g i j, star (A g i j) = A g i j) :
    ∑ g, A.character (g^2) = (Fintype.card G:ℂ) := by
  have term (i j : W) : ∑ g, A g i j * A g j i =
      if i = j then (Fintype.card G / Fintype.card W : ℂ) else 0 := by
    simpa only [real, and_iff_left_of_imp (fun e : i = j => e.symm)] using
      irr.orthogonality i j j i
  simp only [character,sq,map_mul,trace,diag_apply,Matrix.mul_apply]
  rw [sum_comm]
  have each (i : W) : ∑ g, ∑ j, A g i j * A g j i =
      (Fintype.card G / Fintype.card W : ℂ) := by
    rw [sum_comm]
    simp only [term,sum_ite_eq,mem_univ,ite_true]
  simp only [each,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr irr.card_pos.ne')

theorem blocks {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) :
    SquareGroup (∀ j, Perm (Fin (w j))) := by
  intro W _ _ A irr
  have fam := OrbitTensor.complete (fun j (i : YoungDiagram.ofCard (w j)) => specht (w j) i)
    (fun j => isCompleteFamily_specht (w j))
  obtain ⟨f,hf⟩ := fam.exists_equivalent irr
  rw [← hf.character_eq]
  apply orthogonal _ (fam.isIrreducible f)
  intro g a b
  change star (∏ j, specht (w j) (f j) (g j) (a j) (b j)) = _
  rw [star_prod]
  exact prod_congr rfl fun j _ => star_young_apply _ _ _

end Six.OrbitIndicator
