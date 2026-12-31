import Amplify.Plenty

/-!
# Using a single pin for a whole K-orbit
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace OrbitPins
variable {n k m : ℕ} {a b : A n} {p β δ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W U : Set (A n)} {ξ : SumSpace (A n) k}


open Intersections

lemma normalized (c : Across H K) : Normal H K := by
  intro g hg u hu
  rw [c _ hg _ hu,mul_assoc,mul_inv_cancel,mul_one]
  exact hu

def chart (c : Across H K) (m : ℕ) :
    Chart (fun X : blocks K K m => (X.val:Set (Fin n))) H
      (blockMap (normalized c) (normalized c) m) 1 where
  key X := (contains X.property).choose
  within X := (contains X.property).choose_spec
  separate := by
    intro X Y ne
    exact Set.disjoint_left.mpr fun _ p q => ne (Subtype.ext (separate X.property Y.property p q))
  correct := by
    intro g X x
    change x ∈ X.val ↔ g.val.val x ∈ X.val.image g.val.val
    refine ⟨mem_image_of_mem _,?_⟩
    intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    exact g.val.val.injective e ▸ hy
  localBasis := by
    intro X
    obtain ⟨x,e⟩ := (mem_blocks.mp X.property).1
    rw [←e]
    refine ⟨{x},by simp,?_⟩
    intro g hg f y hy
    obtain ⟨u,hu,rfl⟩ := (Ten.LocalBreak.mem_orbit _ _ _).mp
      (mem_inter.mp (show y ∈ cell K K x from hy)).1
    exact (congrArg (fun t : A n => t.val x) (c _ hg _ hu)).trans
      (congrArg u.val (f _ (mem_singleton_self _)))

theorem many : ∀ᶠ n : ℕ in atTop, ∀ {U : Set (A n)} {b : A n},
    Family U b → target n (0.533-0.4645) ≤
      Fintype.card (blocks (span U b) (span U b) (target n 0.4645)) := by
  filter_upwards [Incidences.limits,shiftPower (by norm_num : (0.6015:ℝ) < 1) 2] with n s w
  intro U b h
  let K := span U b
  obtain ⟨Z,big,size⟩ := Incidences.big (M:=K) (K:=K) s h.typical h.typical
  have sub : Z ⊆ large K K (target n 0.4645) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Intersections.cell,inter_self]
    exact Nat.ceil_le.mpr (big x hx).1
  have high := (Nat.cast_le.mpr (card_le_card sub)).trans
    (above (K:=K) h.small (target n 0.4645))
  have p := zero_lt_one.trans_le s.one
  apply Nat.ceil_le.mpr
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos p (0.533:ℝ))
  rw [←rpow_add p,show (0.533:ℝ)-0.4645+0.533=0.6015 by norm_num]
  rw [rpow_one] at w
  linarith only [w,size,high]

#print axioms chart
#print axioms many
end OrbitPins
end
