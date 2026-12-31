import Intersections.Size

/-!
# The number of usable blocks and the total weight they carry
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

theorem logarithmic (s : Sizes n) :
    ∃ i : ℕ, n < 2^i ∧ i+1 ≤ e n := by
  let i := ⌈2*log (n:ℝ)⌉₊
  have p := s.far.pos
  have t : 2*log (n:ℝ) ≤ i := Nat.le_ceil _
  refine ⟨i,?_,?_⟩
  · have b : (n:ℝ) < (2:ℝ)^i := by
      have a := zero_lt_one.trans_le s.one
      rw [←log_lt_log_iff a (by positivity),log_pow]
      linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) i),t,p]
    exact_mod_cast b
  have u : (i:ℝ) < 2*log (n:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have v : 4*log (n:ℝ) ≤ e n := Nat.le_ceil _
  exact_mod_cast (show (i:ℝ)+1 ≤ (e n:ℝ) by linarith only [s.far.large,u,v])

theorem enough (sol : 0.533 ≤ β+γ) (hn : 1 ≤ (n:ℝ))
    (sep : ∀ i j : blocks H K (target n γ), i ≠ j →
      Disjoint (i.val:Set (Fin n)) (j.val:Set (Fin n))) :
    weight (fun X : blocks H K (target n γ) => (X.val:Set (Fin n))) (target n β) := by
  apply ofBlocks (m:=target n γ) sep
  · intro i
    simpa using (mem_blocks.mp i.property).2
  apply le_trans (rpow_le_rpow_of_exponent_le hn sol)
  rw [rpow_add (zero_lt_one.trans_le hn)]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)

theorem many (sol : γ+δ ≤ 0.4645) (cap : β+0.533 ≤ 0.999) :
    ∀ᶠ n : ℕ in atTop, ∀ {U : Set (A n)} {a b : A n},
      Pair U a b → Families.Light U a b δ →
      target n β ≤ Fintype.card (blocks (span U a) (span U b) (target n γ)) := by
  filter_upwards [sizes,shiftPower (by norm_num : (0.999:ℝ) < 1) 3] with n s room
  intro U a b h cheap
  have hn := s.one
  rw [rpow_one] at room
  apply Nat.ceil_le.mpr
  have p := zero_lt_one.trans_le hn
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos p (0.533:ℝ))
  rw [←rpow_add p]
  refine (rpow_le_rpow_of_exponent_le hn cap).trans ?_
  have lower := almost hn sol h cheap
  have upper := above (K:=span U b) h.first.small (target n γ)
  linarith only [lower,upper,room]

#print axioms logarithmic
#print axioms enough
#print axioms many
end Intersections
end
