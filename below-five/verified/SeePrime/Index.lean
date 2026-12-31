import RegularCells.Prime

/-!
# The number of cells in an orbit
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections RegularCells
open Ten.Law ShortNormal
open scoped Classical
noncomputable section
namespace SeePrime
variable {n k m p i : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {d : Gauge (A n)} {R : ℝ}

def tiles (J H K : Subgroup (A n)) (x : Fin n) := (orbit J x).image (cell H K)

theorem tiled (s : Context J H K) (x : Fin n) :
    (tiles J H K x).card*(cell H K x).card ≤ (orbit J x).card := by
  let B := tiles J H K x
  have sub : B.biUnion id ⊆ orbit J x := by
    intro y hy
    obtain ⟨Z,hZ,mem⟩ := mem_biUnion.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hZ
    rw [←(parts J).2 x z hz]
    exact RegularCells.contains s z mem
  have sep : (B:Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro I hI T hT ne
    obtain ⟨z,_,rfl⟩ := mem_image.mp hI
    obtain ⟨w,_,rfl⟩ := mem_image.mp hT
    exact Finset.disjoint_left.mpr (fun y hy ht =>
      ne (((partition_cell H K).2 z y hy).symm.trans ((partition_cell H K).2 w y ht)))
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion sep,←smul_eq_mul,←sum_const]
  apply le_of_eq
  apply sum_congr rfl
  intro Z hZ
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hZ
  exact (same_cell s.first s.second hy).symm

theorem count (s : Gap J H K d x p) (hn : 1 ≤ (n:ℝ)) :
    ((tiles J H K x).card:ℝ) ≤ (n:ℝ)^(0.099:ℝ) := by
  have pos := zero_lt_one.trans_le hn
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos pos (0.4505:ℝ))
  rw [←rpow_add pos,show (0.099:ℝ)+0.4505=0.5495 by norm_num]
  refine (mul_le_mul_of_nonneg_left s.high (Nat.cast_nonneg _)).trans ?_
  rw [←Nat.cast_mul]
  exact (Nat.cast_le.mpr (tiled s.setup x)).trans s.small

#print axioms count
end SeePrime
end
