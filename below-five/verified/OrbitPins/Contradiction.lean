import OrbitPins.Model

/-!
# A first normal closure cannot satisfy all the restrictions

Run the family-valued tree on the large K-orbits. Refinement
uses the order bound for H and does not need an orbit size
assumption on the induced action.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace OrbitPins
variable {n k m : ℕ} {a b : A n} {p β δ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W U : Set (A n)} {ξ : SumSpace (A n) k}


open Families Intersections NoAbelian

theorem refinement (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Subgroup (A n)} {d : Gauge (A n)}, Tight d H →
      ∀ {α : Type} [Fintype α] (f : H →* Perm α), Fintype.card α ≤ n →
      ∃ P : Finset α, (P.card:ℝ) ≤ 10008*(log (n:ℝ))^2 ∧
        Vacancy.Split f (scaled H d 0.312) n r P := by
  filter_upwards [Vacancy.refinement10.{0,0} r,eventually_ge_atTop 1]
    with n use hn
  intro H d tight α _ f deg
  apply use f (scaled H d 0.312) deg
  intro x near
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [scaled_le hn] at near
  have p := tight x.val x.property (near.trans
    (rpow_le_rpow_of_exponent_le one (by norm_num)))
  rw [Subgroup.orderOf_coe] at p
  exact Nat.cast_le.mp (p.trans (by simpa using rpow_le_rpow_of_exponent_le one (by norm_num : (0.533:ℝ) ≤ 1)))

theorem excluded (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
      {a b : A n} {X : Finset (Fin n)}, ShortCycles.Remaining W ξ →
      Restrictions (motion ξ) X U a b → False := by
  filter_upwards [Amplify.prepare series, OrbitPins.many,refinement factor,
    funds (p:=0.312) (β:=0.533) (δ:=0.4645) (z:=0.49)
      (by norm_num) (by norm_num) (by norm_num)] with n supply large split s
  intro k W U ξ a b X bad out
  have ready := supply bad out
  let K := span U b
  let m := target n 0.4645
  let C := OrbitPins.chart (H:=span U a) (K:=K) out.fail.orbits.commute m
  have deg := degree K K m
  obtain ⟨P,base,refine⟩ := split out.first
    (blockMap (normalized (H:=span U a) (K:=K) out.fail.orbits.commute)
      (normalized out.fail.orbits.commute) m) deg
  have low : Bound (motion ξ) 0.533 0.49 := fun _ h => bad.tests.close _
    (h.trans (rpow_le_rpow_of_exponent_le s.size.one (by norm_num)))
  have no := ready.excludes (4*fee n 0.312 (0.533-0.4645))
    (.inl (by linarith only [s.paid,s.ok]))
  obtain ⟨Z,big,g,_,ne,fix,price⟩ :=
    achieve s (by norm_num) (by norm_num) (by norm_num) bad ready.stock no low C base refine
      (large out.fail.orbits.second) deg
  have w := Intersections.enough (β:=0.533-0.4645) (γ:=0.4645)
    (by norm_num) s.size.one C.separate
  apply (low _ price ne).not_ge
  refine (w Z big).trans (Nat.cast_le.mpr (card_le_card ?_))
  exact fun _ h => memFixed.mpr (fix _ (Set.mem_toFinset.mp h))

#print axioms excluded
end OrbitPins
end
