import RegularCells.Orbit

/-!
# The large set on which both speed estimates hold
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}
open Ten.Reload Ten.Passage.Chain
local notation "Fix" => Ten.Passage.Reduce.fixed

def shortLetters (g : A n) := univ.filter (fun x : Fin n => ¬long_period g x)
def tiny (K : Subgroup (A n)) := univ.filter (fun x : Fin n => ¬heavy_point K x)
def region (K : Subgroup (A n)) (g : A n) :=
  univ.filter (fun x : Fin n => heavy_point K x ∧ long_period g x)

theorem mem_region : x ∈ region K g ↔ heavy_point K x ∧ long_period g x := by
  simp only [region,mem_filter,mem_univ,true_and]

theorem uncovered (K : Subgroup (A n)) (g : A n) :
    n ≤ (region K g).card + ((tiny K).card + (shortLetters g).card) := by
  have cover : univ ⊆ region K g ∪ (tiny K ∪ shortLetters g) := by
    intro x _
    by_cases u : heavy_point K x
    · by_cases v : long_period g x
      · exact mem_union_left _ (mem_region.mpr ⟨u,v⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,v⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,u⟩))
  have a := card_le_card cover
  rw [card_univ,Fintype.card_fin] at a
  exact a.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))

theorem short_count (hn : 1 ≤ (n:ℝ)) (h : Sparse g 0.50695) :
    ((shortLetters g).card:ℝ) ≤ (n:ℝ)^(0.9999:ℝ) := by
  have sub : ∀ x ∈ shortLetters g, MulAction.period g x ∈ PrimeCounts.small n 0.49295 :=
    fun _ hx => PrimeCounts.in_small (Ten.Periods.positive _ _)
      (lt_of_not_ge (mem_filter.mp hx).2).le
  refine (PrimeCounts.hits h sub).trans ?_
  rw [show (0.9999:ℝ)=0.49295+0.50695 by norm_num,rpow_add (zero_lt_one.trans_le hn)]
  exact mul_le_mul_of_nonneg_right PrimeCounts.small_card (by positivity)

theorem many (hn : 1 ≤ (n:ℝ)) (h : Sparse g 0.50695)
    (few : ((tiny K).card:ℝ) ≤ (n:ℝ)^(0.998:ℝ))
    (price : 4*(n:ℝ)^(0.9999:ℝ) ≤ n) : (n:ℝ)/2 ≤ (region K g).card := by
  have l := Nat.cast_le (α:=ℝ) |>.mpr (uncovered K g)
  rw [Nat.cast_add,Nat.cast_add] at l
  linarith only [l,few,price,short_count hn h,rpow_le_rpow_of_exponent_le hn
    (show (0.998:ℝ) ≤ 0.9999 by norm_num)]

theorem profile :
    ∀ᶠ n : ℕ in atTop, ∀ {J H K : Subgroup (A n)} {g : A n}, Setting J H K g →
      ((tiny K).card:ℝ) ≤ (n:ℝ)^(0.998:ℝ) →
      PrimeCounts.Profile J g (region K g) (turns K g) (returning K g) (marker J K g) := by
  filter_upwards [Ten.Periods.uniformFactors (by norm_num : (0:ℝ)<0.0001)
    (by norm_num : (0:ℝ)<1),shiftPower (by norm_num : (0.9999:ℝ)<1) 4]
    with n divs room
  intro J H K g s small
  rw [rpow_one] at room
  refine ⟨many s.hn s.sparse small room,fun x _ => s.period x,?_,fun x _ => s.low x,
    fun _ _ => (positive _ _ _ _).ne',fun _ _ => marker_le _ _ _ _,?_,?_⟩
  · intro x hx
    exact (s.price (mem_region.mp hx).1).trans (rpow_le_rpow_of_exponent_le s.hn (by norm_num))
  · exact fun _ h => s.limit (mem_region.mp h).1 divs
  intro y hy p prime v hv pow miss
  obtain ⟨a,b⟩ := mem_region.mp hy
  exact s.missing a b prime hv pow miss

#print axioms many
#print axioms profile
end RegularCells
end
