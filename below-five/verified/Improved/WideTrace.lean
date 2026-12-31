import Improved.Filter
import Improved.Shapes
import GroupDiameter.TwistedTraces

/-!
# Trace comparison for two consecutive powers

Use only a 1/r fraction of the coordinates. On any positive walk,
the rth power is controlled by twisted traces of the (r−1)st power.
-/
noncomputable section
open Equiv Equiv.Perm GroupDiameter Finset Matrix UnitaryRep
open scoped ComplexOrder
namespace Diameter250.Parts
variable {n h ℓ r : ℕ} {ν : Law (Perm (Fin n))}

theorem compare (pd : PositiveDefinite ν) (e : Fin h ↪ Fin ℓ)
    (big : 2 ≤ r) (enough : r*h ≤ ℓ) :
    fixedTuples ℓ (ν ^ r) ≤
      r * (1 + 2 * (((unif (Perm (Fin h))).ex fun π =>
        twistedTrace (ν ^ (r-1)) (viaEmbeddingHom e π)^2) * (h+1:ℝ)^(2*h.sqrt))) := by
  have pos : 0 ≤ (unif (Perm (Fin h))).ex (fun π =>
        twistedTrace (ν ^ (r-1)) (viaEmbeddingHom e π)^2) :=
    Law.ex_nonneg _ _ (fun _ => sq_nonneg _)
  have q : (Fintype.card (YoungDiagram.ofCard h):ℝ) ≤ (h+1:ℝ)^(2*h.sqrt) := by
    exact_mod_cast shapes h
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q pos) (by norm_num : (0:ℝ) ≤ 2)))
      (Nat.cast_nonneg r))
  simp only [fixedTuples_eq_tr,tr,map_pow,twistedTrace_eq_trace]
  exact frame (isCompleteFamily_specht h) (reorder n ℓ) (pd _) transform_mul_reorder e big enough

end Diameter250.Parts
