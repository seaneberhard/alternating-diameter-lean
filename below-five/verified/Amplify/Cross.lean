import Amplify.Order

/-!
# Subgroups in a cheap first normal closure
-/
open Finset Equiv Real Filter WeightedTree Copies Ten.LocalBreak
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace Amplify
variable {n k m : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k} {d : Gauge (A n)}

open SparseAction

def family (R : Subgroup H) := univ.image (fun x : R => x.val.val)

theorem family_card (R : Subgroup H) : (family R).card = Nat.card R := by
  rw [family,card_image_of_injective _ (fun _ _ h => Subtype.ext (Subtype.ext h)),
    card_univ,Nat.card_eq_fintype_card]

theorem no_cross (e : Incidences.Excludes d H) (low : InnerClass.Full d H) :
    CrossBound H n := by
  intro R S hr hs h
  have cheap (T : Subgroup H) : Families.Cheap H d ((n:ℝ)^(0.85:ℝ)) (family T) := by
    have sub : acts (family T) H := by
      intro g hg
      obtain ⟨u,_,rfl⟩ := mem_image.mp hg
      exact u.val.property
    exact ⟨sub,fun _ m => low _ (sub _ m)⟩
  apply e _ (.inr low) _ _ (cheap R) (cheap S) (by rwa [family_card]) (by rwa [family_card])
  intro g hg t ht
  obtain ⟨x,_,rfl⟩ := mem_image.mp hg
  obtain ⟨y,_,rfl⟩ := mem_image.mp ht
  have z := Subgroup.commutator_eq_bot_iff_le_centralizer.mp h x.property
  exact congrArg (fun u : H => u.val)
    (Subgroup.mem_centralizer_iff.mp z y.val y.property).symm

def cut (n : ℕ) := ⌊(n:ℝ)^(0.533:ℝ)⌋₊

theorem few_points (sp : Incidences.Sparse d) (low : InnerClass.Full d H) (one : 1 ≤ (n:ℝ)) :
    Sparse H (Fin n) (cut n) := by
  intro g ne
  have h : fixed (Fin n) g = Ten.Passage.Reduce.fixed g.val := by
    ext x
    rw [mem_fixed,Ten.Passage.Reduce.memFixed]
    rfl
  rw [h]
  apply Nat.le_floor
  exact (sp g.val ((low _ g.property).trans (rpow_le_rpow_of_exponent_le one (by norm_num)))
    (fun e => ne (Subtype.ext e))).le

end Amplify
end
