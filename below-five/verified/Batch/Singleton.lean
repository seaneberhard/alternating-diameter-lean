import Batch.Failure

/-!
# The first run on singletons

The block action of the full alternating group on singleton sets has
one-point bases. In particular the first outcome needs no structural
information about block actions of other groups.
-/
open Real Finset Equiv Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual ShortNormal FromSeed WeightedTree
open scoped Classical
noncomputable section
namespace Pinned
variable {n k : ℕ} {S : Set (A n)} {ξ : SumSpace (A n) k}

def pointMap (n : ℕ) : (⊤ : Subgroup (A n)) →* Perm (Fin n) :=
  (alternatingGroup (Fin n)).subtype.comp (⊤ : Subgroup (A n)).subtype

def pointChart {e : ℕ} (he : 1 ≤ e) : Chart (fun i => {i}) ⊤ (pointMap n) e where
  key := id
  within _ := rfl
  separate := by
    intro i j ne
    exact Set.disjoint_singleton.mpr ne
  correct := by
    intro u i z
    change z = i ↔ u.val.val z = u.val.val i
    exact u.val.val.injective.eq_iff.symm
  localBasis := by
    intro i
    exact ⟨{i},by simpa using he,fun u _ h => by simpa using h⟩

theorem Plan.singleton (p : Plan n) (gen : Subgroup.closure S = ⊤)
    (bad : ShortCycles.Remaining S ξ) (all : Vacancy.Uniform (motion ξ) p.r)
    (room : 10008*(log (n:ℝ))^2 ≤ (p.a:ℝ)*p.q) (base : 1 ≤ p.e)
    (many : p.b ≤ n) (size : (n:ℝ)^(0.533:ℝ) ≤ p.b) :
    Outcome (motion ξ) (10008*(log (n:ℝ))^2+2*p.D*Vacancy.width n)
      p.v p.t p.small p.middle p.large := by
  let C := pointChart (n:=n) base
  have w : weight (fun i : Fin n => {i}) p.b :=
    ofBlocks (m:=1) C.separate (by simp) (by simpa using size)
  simpa only [card_empty,Nat.cast_zero,zero_add] using
    p.produce (X:=∅) gen bad all C (by intro g _; exact Subgroup.mem_top _)
      (by simpa using room) (by simpa using many) (by simp) w

#print axioms Plan.singleton
end Pinned
end
