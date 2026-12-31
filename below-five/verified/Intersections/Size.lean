import Intersections.Action
import Families.Multiplicity

/-!
# Sizes of the new blocks

Only a one-sided multiplicity bound is needed for this restart.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Intersections
variable {n k : ℕ} {p β δ γ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W U : Set (A n)} {a b : A n} {ξ : SumSpace (A n) k}
local notation "O" => Ten.LocalBreak.orbit

theorem cell_size (hn : 1 ≤ (n:ℝ)) (v : γ+δ ≤ 0.4645) (c : Across H K) (x : Fin n)
    (light : x ∉ heavy H K (target n δ))
    (big : (n:ℝ)^(0.4645:ℝ) ≤ ((O K x).card:ℝ)) :
    target n γ ≤ (cell H K x).card := by
  obtain ⟨l,e,t⟩ := c.index x
  have cut : l < target n δ := by
    by_contra! h
    apply light
    rw [heavy_mem,e]
    exact Nat.mul_le_mul_right _ h
  have r : (l:ℝ) ≤ (n:ℝ)^δ := (Nat.lt_ceil.mp cut).le
  have np := zero_lt_one.trans_le hn
  apply Nat.ceil_le.mpr
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos np δ)
  rw [←rpow_add np]
  refine (rpow_le_rpow_of_exponent_le hn v).trans (big.trans ?_)
  rw [t,Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)

def large (H K : Subgroup (A n)) (m : ℕ) :=
  univ.filter (fun x => m ≤ (cell H K x).card)

theorem almost (hn : 1 ≤ (n:ℝ)) (v : γ+δ ≤ 0.4645)
    (h : Pair U a b) (cheap : Families.Light U a b δ) :
    (n:ℝ) ≤ ((large (span U a) (span U b) (target n γ)).card:ℝ)+2*(n:ℝ)^(0.999:ℝ) := by
  let H := span U a
  let K := span U b
  let small := univ.filter (fun x => ((O K x).card:ℝ) < (n:ℝ)^(0.4645:ℝ))
  let L := large H K (target n γ)
  let D := heavy H K (target n δ)
  have cover : univ ⊆ L ∪ (D ∪ small) := by
    intro x _
    by_cases p : x ∈ D
    · exact mem_union_right _ (mem_union_left _ p)
    by_cases q : x ∈ small
    · exact mem_union_right _ (mem_union_right _ q)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,cell_size hn v h.commute _ p ?_⟩)
    exact le_of_not_gt (fun t => q (mem_filter.mpr ⟨mem_univ _,t⟩))
  have b : n ≤ L.card+(D.card+small.card) := by
    conv_lhs => rw [← Fintype.card_fin n,← card_univ]
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have d : (D.card:ℝ) ≤ (n:ℝ)^(0.999:ℝ) := cheap
  have s : (small.card:ℝ) ≤ (n:ℝ)^(0.999:ℝ) :=
    h.second.typical.trans (rpow_le_rpow_of_exponent_le hn (by norm_num))
  have c : (n:ℝ) ≤ (L.card:ℝ)+((D.card:ℝ)+small.card) := by exact_mod_cast b
  change (n:ℝ) ≤ (L.card:ℝ)+_
  linarith only [c,d,s]

theorem degree (H K : Subgroup (A n)) (m : ℕ) : Fintype.card (blocks H K m) ≤ n := by
  rw [Fintype.card_coe,blocks]
  exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

theorem above (h : ∀ x, ((O H x).card:ℝ) < (n:ℝ)^(0.533:ℝ)) (m : ℕ) :
    ((large H K m).card:ℝ) ≤ (Fintype.card (blocks H K m):ℝ)*(n:ℝ)^(0.533:ℝ) := by
  have cover : large H K m ⊆ (blocks H K m).biUnion id := by
    intro x hx
    exact mem_biUnion.mpr ⟨_,mem_blocks.mpr ⟨⟨x,rfl⟩,(mem_filter.mp hx).2⟩,
      (partition_cell H K).1 x⟩
  refine (Nat.cast_le.mpr ((card_le_card cover).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,Fintype.card_coe,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum ?_
  intro Z hZ
  obtain ⟨x,rfl⟩ := (mem_blocks.mp hZ).1
  exact (Nat.cast_le.mpr (card_le_card (show cell H K x ⊆ O H x from inter_subset_left))).trans (h x).le

#print axioms cell_size
#print axioms almost
#print axioms above
end Intersections
end
