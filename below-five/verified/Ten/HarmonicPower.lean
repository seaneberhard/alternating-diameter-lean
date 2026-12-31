import Ten.HarmonicTrace
import Ten.RowSpectrum

/-!
# Nonnegative spectrum at every degree

Embed a harmonic component into the space of tuples of the longest
length. Only positivity at that length is needed here.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {I K X : Type*} [Fintype I] [Fintype K] [Fintype X]
    (w : K → ℝ) (g : K → Perm X)

theorem sub_sums (large : 2 * Fintype.card I ≤ Fintype.card X)
    (pos : (Twist.matrix I w g).PosSemidef) (S : Finset I) : PowerSums (piece w g ↥S) := by
  let e : Row I X ≃ₗ[ℝ] EuclideanSpace ℝ (I ↪ X) := (WithLp.linearEquiv 2 ℝ _).symm
  let J := e.toLinearMap.comp ((decomp large).toLinearMap.comp
    (LinearMap.single ℝ (fun T : Finset I => space ↥T X) S))
  have eq (v : space ↥S X) : J v = e (pull S v.val) := congrArg e (decomp_single large S v)
  have hi : Function.Injective J := by
    intro x y he
    have a := congrFun ((decomp large).injective (e.injective he)) S
    change (Pi.single S x : Parts I X) S = (Pi.single S y : Parts I X) S at a
    rwa [Pi.single_eq_same,Pi.single_eq_same] at a
  refine restrict_sums (Matrix.isPositive_toEuclideanLin_iff.mpr pos) _ J hi fun v => ?_
  rw [eq,eq]
  change e (pull S (op w g ↥S v.val)) = e ((Twist.matrix I w g).toLin' (pull S v.val))
  rw [← on_pull,op_matrix]

theorem degree_sums (large : 2 * Fintype.card I ≤ Fintype.card X)
    (pos : (Twist.matrix I w g).PosSemidef) {r : ℕ} (hr : r ≤ Fintype.card I) :
    PowerSums (piece w g (Fin r)) := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (n:=r) (s:=(univ : Finset I)) (by simpa using hr)
  obtain ⟨d,a,ha,h⟩ := sub_sums w g large pos S
  refine ⟨d,a,ha,fun k => ?_⟩
  exact (change_mass (Finset.equivFinOfCardEq hs) w g k).symm.trans (h k)

end Ten.Harmonic

#print axioms Ten.Harmonic.degree_sums
