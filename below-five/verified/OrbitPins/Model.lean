import OrbitPins.Chart

/-!
# Realising the family-valued tree with an external noncommutation test
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace OrbitPins
open Families
variable {n k : ℕ} {p β δ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W : Set (A n)} {ξ : SumSpace (A n) k}

variable {α : Type} [Fintype α] {B : α → Set (Fin n)}
    {f : H →* Perm α} {P : Finset α}

def build (s : Funds n p β δ z) (le : δ ≤ β) (hp : p ≤ 1.093) (hz : z ≤ 1.739)
    (bad : ShortCycles.Remaining W ξ) (stock : Plenty H (motion ξ) p)
    (no : Exclusion H (motion ξ) (4*fee n p (β-δ)))
    (u : Bound (motion ξ) β z) (C : Chart B H f 1)
    (base : (P.card:ℝ) ≤ 10008*log (n:ℝ)^2)
    (refine : Vacancy.Split f (scaled H (motion ξ) p) n factor P) :
    Scheme α (Node (P.image C.key) (depth n) (Vacancy.width n))
      (Vacancy.width n) (steps n 0.10) (target n (β-δ)) (depth n) factor
      (height n (target n (β-δ))) (motion ξ) ((n:ℝ)^(p+0.0005)) ((n:ℝ)^(p+0.002)) where
  B := B
  W x := allowed H (motion ξ) p x.pins
  H := H
  level x := x.level
  inside _ _ m := m.1
  cheap _ _ m := m.2.1
  plenty := by
    intro x
    apply stock
    have h := s.size_node ((Nat.cast_le.mpr card_image_le).trans base) x
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) h
  ceiling := s.top
  safe := s.safe u
  exclude := no
  supply := s.many
  invariant _ := C.act (fun _ m => m.1)
  reverse _ := allowed_rev _ _ _ _
  normal x g _ price := s.normal bad hp hz x.pins g price
  seed x Y h := seed C stock s.large s.start
    (s.size_node ((Nat.cast_le.mpr card_image_le).trans base) x) Y h
  refinement := by
    intro x low Y _
    have hn : 1 ≤ n := by have := s.size.hn; omega
    obtain ⟨Z,size,rule⟩ := refine_disk C hn x.contains s.distance refine Y
    refine ⟨x.child Z size low,allowed_sub subset_union_left,le_rfl,?_⟩
    intro y i hi sub
    exact (rule _ _ hi sub).imp_left (fun h => h.trans s.size.M.1)
  room := le_rfl
  shrink := factor_pos
  positive := (target_bounds s.size.one (sub_nonneg.mpr le)).1
  budget := by positivity
  price := by positivity

theorem achieve (s : Funds n p β δ z) (le : δ ≤ β) (hp : p ≤ 1.093) (hz : z ≤ 1.739)
    (bad : ShortCycles.Remaining W ξ) (stock : Plenty H (motion ξ) p)
    (no : Exclusion H (motion ξ) (4*fee n p (β-δ)))
    (u : Bound (motion ξ) β z) (C : Chart B H f 1)
    (base : (P.card:ℝ) ≤ 10008*log (n:ℝ)^2)
    (refine : Vacancy.Split f (scaled H (motion ξ) p) n factor P)
    (large : target n (β-δ) ≤ Fintype.card α) (deg : Fintype.card α ≤ n) :
    ∃ Z : Finset α, target n (β-δ) ≤ Z.card ∧ ∃ g ∈ H, g ≠ 1 ∧
      fixes g (letters B Z) ∧ (motion ξ).dist g ≤ (n:ℝ)^z := by
  let M := build s le hp hz bad stock no u C base refine
  obtain ⟨Z,big,g,hg,ne,fixed,cost⟩ := M.finish (Node.root _ _ _) rfl large
    (deg.trans_lt (deep s.size.one))
  refine ⟨Z,big,g,hg,ne,fixed,?_⟩
  exact le_trans (le_add_of_nonneg_right (by positivity)) (cost.trans s.range)

#print axioms build
#print axioms achieve
end OrbitPins
end
