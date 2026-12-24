import Improved.Variance

/-!
# Intersecting with an almost full row
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

lemma fixed_target (μ : Babai.Law B) {D : Finset (Fin n)} (c : D.card ≤ d)
    (e : (1-4*δ n)*d ≤ (D.card:ℝ)) : Target μ ∅ (fun _ => D) d := by
  refine ⟨by simp,fun _ _ _ => rfl,fun _ => c,by simp,?_⟩
  simpa only [μ.const] using e

namespace Scene
variable (o : Scene S r)
include o

lemma best_row : ∃ x : Fin n, (1-4*δ n)*o.d ≤ (#(row o.G x):ℝ) := by
  let : NeZero n := ⟨by have := o.tall.size;omega⟩
  have b : (∑ _ : Fin n, (1-4*δ n)*o.d) ≤ ∑ i, (#(row o.G i):ℝ) := by
    rw [row_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_trans _ o.diag.edges
    linarith only [mul_nonneg (tiny o.tall).1.le (mul_nonneg o.tall.pos.le o.dp.le)]
  obtain ⟨x,_,e⟩ := exists_le_of_sum_le univ_nonempty b
  exact ⟨x,e⟩

theorem shrink (b : Preserved S (n:ℝ) T W) :
    ∃ Z U, Advance S T Z U ∧ U ⊆ W ∧ |(U.card:ℝ)-expected W o.d| ≤
      2*√(expected W o.d)+10*δ n*expected W o.d := by
  obtain ⟨x,e⟩ := o.best_row
  have q : row o.G x ⊆ row o.H x := fun _ t => row_iff.mpr (o.diag.sub (row_iff.mp t))
  obtain ⟨v,hv,m⟩ := both_rows
    (fixed_target o.μ (o.diag.outG.out x) e)
    (fixed_target o.μ (o.diag.bounded.out x) (e.trans (Nat.cast_le.mpr (card_le_card q))))
    o.accurate W
  let D := insert x o.P
  have shift (g : A n) (hg : g ∈ ball S r) (pin : Pins g (D.image v.val.symm))
      (w : ∀ i ∈ W, g.val i ∈ W) (i : Fin n) (hi : i ∈ cut W (row o.G x) v.val) :
      g.val i ∈ cut W (row o.H x) v.val := by
    obtain ⟨wi,a⟩ := mem_filter.mp hi
    have c : (v.val (v.val.symm x),v.val i) ∈ o.G := by
      rw [Equiv.apply_symm_apply]
      exact row_iff.mp a
    have s : Pins g (o.P.image v.val.symm) :=
      fun j hj => pin _ (image_subset_image (subset_insert x o.P) hj)
    have f := o.shifts hv hg s c
    rw [pin _ (mem_image_of_mem _ (mem_insert_self x o.P)),Equiv.apply_symm_apply] at f
    exact mem_filter.mpr ⟨w _ wi,row_iff.mpr f⟩
  obtain ⟨Z,U,a,u,f⟩ := o.make b v ((card_insert_le x o.P).trans (Nat.succ_le_succ o.pins)) shift
  exact ⟨Z,U,a,f.trans (filter_subset _ _),m _ u f⟩

end Scene

end Diameter250.Initial
