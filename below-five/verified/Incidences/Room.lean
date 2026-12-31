import Incidences.Upper

/-!
# The numerical gap and a common large set of letters
-/
open Finset Real Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open Copies
open scoped Classical
noncomputable section
namespace Incidences
variable {n m q r : ℕ} {H K J M : Subgroup (A n)} {X Z : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v p g : A n} {d : Gauge (A n)} {B R L D : ℝ}
    {x y z : Fin n} {f : Fin r → A n}
local notation "O" => Ten.LocalBreak.orbit

open Ten.Passage.Chain.Residual Ten.Reload
theorem limits : ∀ᶠ n : ℕ in atTop, Limits n := by
  filter_upwards [eventually_ge_atTop 1, familySize,
    shiftPower (by norm_num : (0.96:ℝ)<1.11) 8,shiftPower (by norm_num : (0.49:ℝ)<0.51) 2,
    shiftPower (by norm_num : (0.998:ℝ)<1) 4,shiftPower (by norm_num : (0.137:ℝ)<0.15) 13]
    with n h f c d m w
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have np := zero_lt_one.trans_le a
  rw [rpow_one] at m
  refine ⟨a,?_,d,m,?_,f⟩
  · linarith only [c,rpow_le_rpow_of_exponent_le a (by norm_num : (0.85:ℝ) ≤ 0.96)]
  rw [sq,←rpow_add np,show (0.0685:ℝ)+0.0685=0.137 by norm_num]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) (by positivity)) w

def little (K : Subgroup (A n)) :=
  univ.filter fun z => ((O K z).card:ℝ) < (n:ℝ)^(0.4645:ℝ)

lemma big (s : Limits n) (k : ((little K).card:ℝ) ≤ (n:ℝ)^(0.998:ℝ))
    (m : ((little M).card:ℝ) ≤ (n:ℝ)^(0.998:ℝ)) :
    ∃ Z, Large K M Z ((n:ℝ)^(0.4645:ℝ)) ∧ (n:ℝ) ≤ 2*Z.card := by
  let A := little K ∪ little M
  refine ⟨univ \ A,?_,?_⟩
  · intro x hx
    have e := (mem_sdiff.mp hx).2
    simp [A,little] at e
    exact e
  have e : n ≤ (univ \ A).card+((little K).card+(little M).card) := by
    have u := card_union_le (little K) (little M)
    have b := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ,Fintype.card_fin] at b
    change A.card ≤ _ at u
    omega
  have v : (n:ℝ) ≤ ((univ \ A).card:ℝ)+((little K).card+(little M).card:ℝ) := by
    exact_mod_cast e
  linarith only [k,m,v,s.many]

lemma ratio (s : Limits n) :
    (n:ℝ)^(0.533:ℝ) = (n:ℝ)^(0.0685:ℝ)*(n:ℝ)^(0.4645:ℝ) := by
  rw [←rpow_add (zero_lt_one.trans_le s.one), show (0.0685:ℝ)+0.4645=0.533 by norm_num]

end Incidences
end
