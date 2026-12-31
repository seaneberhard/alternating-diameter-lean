import Families.Budget

/-!
# Realising the family-valued tree in a subgroup
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n k : ℕ} {p β δ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W : Set (A n)} {ξ : SumSpace (A n) k}

variable {α : Type} [Fintype α] {B : α → Set (Fin n)}
    {f : H →* Perm α} {P : Finset α}

def model (s : Funds n p β δ z) (le : δ ≤ β) (hp : p ≤ 1.093) (hz : z ≤ 1.739)
    (bad : ShortCycles.Remaining W ξ) (a : Prepared H K (motion ξ) p β δ X)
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
    apply a.plenty
    have h := s.size_node ((Nat.cast_le.mpr card_image_le).trans base) x
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) h
  ceiling := s.top
  safe := s.safe u
  exclude := s.exclude a u
  supply := s.many
  invariant _ := C.act (fun _ m => m.1)
  reverse _ := allowed_rev _ _ _ _
  normal x g _ price := s.normal bad hp hz x.pins g price
  seed x Y h := seed C a.plenty s.large s.start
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

theorem succeed (s : Funds n p β δ z) (le : δ ≤ β) (hp : p ≤ 1.093) (hz : z ≤ 1.739)
    (bad : ShortCycles.Remaining W ξ) (a : Prepared H K (motion ξ) p β δ X)
    (u : Bound (motion ξ) β z) (C : Chart B H f 1)
    (base : (P.card:ℝ) ≤ 10008*log (n:ℝ)^2)
    (refine : Vacancy.Split f (scaled H (motion ξ) p) n factor P)
    (large : target n (β-δ) ≤ Fintype.card α) (deg : Fintype.card α ≤ n) :
    ∃ Z : Finset α, target n (β-δ) ≤ Z.card ∧ ∃ g ∈ H, g ≠ 1 ∧
      fixes g (letters B Z) ∧ (motion ξ).dist g ≤ (n:ℝ)^z := by
  let M := model s le hp hz bad a u C base refine
  obtain ⟨Z,big,g,hg,ne,fixed,cost⟩ := M.finish (Node.root _ _ _) rfl large
    (deg.trans_lt (deep s.size.one))
  refine ⟨Z,big,g,hg,ne,fixed,?_⟩
  exact le_trans (le_add_of_nonneg_right (by positivity)) (cost.trans s.range)

#print axioms model
#print axioms succeed
end Families
end

/-!
# Applying the tree to one point per selected letter
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n k : ℕ} {p β δ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W : Set (A n)} {ξ : SumSpace (A n) k}

def onPoints (s : Respect H X) : H →* Perm X :=
  let _ := s.act
  MulAction.toPermHom H X

def chart (s : Respect H X) : Chart (fun i => {i.val}) H (onPoints s) 1 where
  key := Subtype.val
  within _ := rfl
  separate := by
    intro i j ne
    exact Set.disjoint_singleton.mpr (fun eq => ne (Subtype.ext eq))
  correct := by
    intro u i z
    change z = i.val ↔ u.val.val z = u.val.val i.val
    exact u.val.val.injective.eq_iff.symm
  localBasis := by
    intro i
    exact ⟨{i.val},by simp,fun u _ h => by simpa using h⟩

theorem count {g : A n} {Z : Finset X}
    (fix : fixes g (letters (fun i : X => {i.val}) Z)) :
    Z.card ≤ (X ∩ Ten.Passage.Reduce.fixed g).card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro x hx
  exact mem_inter.mpr ⟨x.property,Ten.Passage.Reduce.memFixed.mpr (fix x.val ⟨x,hx,rfl⟩)⟩

theorem impossible (s : Funds n p β δ z) (le : δ ≤ β) (hp : p ≤ 1.093) (hz : z ≤ 1.739)
    (bad : ShortCycles.Remaining W ξ) (a : Prepared H K (motion ξ) p β δ X)
    (u : Bound (motion ξ) β z)
    (split : ∀ {α : Type} [Fintype α] (f : H →* Perm α), Fintype.card α ≤ n →
      ∃ P : Finset α, (P.card:ℝ) ≤ 10008*(log (n:ℝ))^2 ∧
        Vacancy.Split f (scaled H (motion ξ) p) n factor P) : False := by
  have deg : Fintype.card X ≤ n := by
    rw [Fintype.card_coe]
    exact (card_le_univ X).trans_eq (Fintype.card_fin _)
  have large : target n (β-δ) ≤ Fintype.card X := by
    rw [Fintype.card_coe]
    refine le_trans ?_ a.sample.space.le
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨P,base,refine⟩ := split (onPoints a.sample.copies.stable) deg
  obtain ⟨Z,big,g,hg,ne,fixed,cost⟩ := succeed s le hp hz bad a u
    (chart a.sample.copies.stable) base refine large deg
  exact (u g cost ne).not_ge (a.sample.lift_fixed hg (big.trans (count fixed)))

#print axioms impossible
end Families
end

/-!
# The multiplicity bound, in either direction

The normal closure indexed by a is the one with bounded displacement.
The proof needs no displacement bound on b.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n k : ℕ} {p β δ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W : Set (A n)} {ξ : SumSpace (A n) k}

variable {U : Set (A n)}

def Light (U : Set (A n)) (a b : A n) (δ : ℝ) :=
  ((heavy (span U a) (span U b) (target n δ)).card:ℝ) ≤ (n:ℝ)^(0.999:ℝ)

theorem multiplicity (series : SeriesCost.Input.{0})
    (hp : 0.043 ≤ p) (top : p ≤ 1.093) (pos : 0 ≤ δ)
    (lt : δ ≤ β) (room : 2*β-δ < 0.999)
    (slack : p+2*(β-δ)+0.005 < z) (hz : z ≤ 1.739) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Remaining W ξ → (∀ u ∈ U, u⁻¹ ∈ U) →
      (∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
      Tests (motion ξ) p ((n:ℝ)^β) → Bound (motion ξ) β z →
      ∀ a b, Pair U a b → (motion ξ).dist a ≤ (n:ℝ)^(p-0.001) → Light U a b δ := by
  filter_upwards [prepare series hp top pos lt room,
    funds (by linarith only [lt,room] : β < 1) lt slack, Families.split factor]
    with n get s cut
  intro k W U ξ bad symm cost tests bound a b pair price
  apply le_of_not_gt
  intro many
  obtain ⟨X,data⟩ := get bad symm cost tests a b pair price many
  exact impossible s lt top hz bad data bound (cut data)

theorem first (series : SeriesCost.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Remaining W ξ → (∀ u ∈ U, u⁻¹ ∈ U) →
      (∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
      ∀ a b, Pair U a b → (motion ξ).dist a ≤ (n:ℝ)^(1.072:ℝ) → Light U a b 0.304 := by
  filter_upwards [multiplicity (p:=1.073) (β:=0.57) (δ:=0.304) (z:=1.611) series
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), eventually_ge_atTop 1] with n use hn
  intro k W U ξ bad symm cost a b pair price
  exact use bad symm cost (first_tests (by exact_mod_cast hn) bad)
    bad.laterTests.high a b pair
    (by rw [show (1.073:ℝ)-0.001=1.072 by norm_num]; exact price)

#print axioms multiplicity
#print axioms first
end Families
end
