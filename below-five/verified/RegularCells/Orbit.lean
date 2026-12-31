import RegularCells.Scale

/-!
# The ambient orbit is small if period classes are sparse
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}
open Ten.Reload Ten.Passage.Chain
local notation "Fix" => Ten.Passage.Reduce.fixed

theorem same_cell (u : Normal J H) (v : Normal J K) (h : y ∈ orbit J x) :
    (cell H K y).card = (cell H K x).card := by
  obtain ⟨w,hw,rfl⟩ := (mem_orbit _ _ _).mp h
  rw [←u.mapping v hw,card_image_of_injective _ w.val.injective]

theorem carry (v : Normal J K) (h : y ∈ orbit J x) (b : heavy_point K x) :
    heavy_point K y := by
  have eq := same_cell v v h
  unfold Intersections.cell at eq
  rw [Finset.inter_self,Finset.inter_self] at eq
  rwa [heavy_point,eq]

namespace Setting
variable (s : Setting J H K g)
include s

theorem list_period (h : heavy_point K x) (y : Fin n) (hy : y ∈ orbit J x) :
    MulAction.period g y ∈ (PrimeCounts.small n 0.04245 ×ˢ
      (cell H K x).card.divisors).image (fun i => i.1*i.2) := by
  have dvd := s.toContext.divides y (Subgroup.zpowers_le.mpr s.hg)
  rw [same_cell s.first s.second hy] at dvd
  have nz := card_pos.mpr ⟨x,(partition_cell H K).1 x⟩
  exact mem_image.mpr ⟨(turns K g y,returning K g y),mem_product.mpr
    ⟨PrimeCounts.in_small (s.turn_pos _) (s.price (carry s.second hy h)),
      Nat.mem_divisors.mpr ⟨dvd,nz.ne'⟩⟩,(s.period _).symm⟩

theorem limit (h : heavy_point K x)
    (factors : ∀ d : ℕ, (d:ℝ) ≤ (n:ℝ)^(1:ℝ) →
      (d.divisors.card:ℝ) ≤ (n:ℝ)^(0.0001:ℝ)) :
    ((orbit J x).card:ℝ) ≤ (n:ℝ)^(0.5495:ℝ) := by
  have hn := s.hn
  have np := zero_lt_one.trans_le hn
  refine (PrimeCounts.hits s.sparse (s.list_period h)).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) (by positivity))
  rw [card_product,Nat.cast_mul]
  have divs := factors _ ((s.upper x).trans (rpow_le_rpow_of_exponent_le hn (by norm_num)))
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul PrimeCounts.small_card divs (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [←rpow_add np,←rpow_add np]
  exact rpow_le_rpow_of_exponent_le hn (by norm_num)

#print axioms limit
end Setting
end RegularCells
end
