import Six.TrainingLayers
import Six.WalkComplete

/-!
# Powers at the selected training radius
Paper, lines 3100 and 3126–3149. The threshold contributes exp(√log n).
After allowing for the integer part of the seed cutoff, this is enough
to bound all powers used in training by a fixed fraction of the radius.
-/

noncomputable section
namespace Six.WalkTrainPower

open Real Babai.Alt Diameter250 GroupDiameter OnAlt

variable {n k : ℕ} {S : Finset (A n)} {V : Law (A n)} {u : A n}
  {z : OnAlt.Vector n k} {q : CostSaving.State} {v : CostTrain.Column}

theorem range (selected : CostTrain.Selected n q v) :
    0.56 ≤ (v.delta : ℝ) / 100 ∧ (v.delta : ℝ) / 100 ≤ 1 := by
  have all : ∀ w ∈ CostTrain.columns, 56 ≤ w.delta ∧ w.delta ≤ 100 := by decide
  obtain ⟨lo, hi⟩ := all v selected.1
  have a : (56 : ℝ) ≤ v.delta := by exact_mod_cast lo
  have b : (v.delta : ℝ) ≤ 100 := by exact_mod_cast hi
  constructor <;> linarith only [a, b]

theorem delta (hn : Room n) (selected : CostTrain.Selected n q v) :
    (n : ℝ) ^ (0.55 : ℝ) ≤ (⌊(n : ℝ) ^ ((v.delta : ℝ) / 100)⌋₊ : ℝ) ∧
      ⌊(n : ℝ) ^ ((v.delta : ℝ) / 100)⌋₊ ≤ n := by
  obtain ⟨lo, hi⟩ := range selected
  constructor
  · apply (WalkSeed.cutoff_lower hn).trans
    exact Nat.cast_le.mpr (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn.one.le lo))
  · apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hn.one.le hi).trans_eq (Real.rpow_one _)

theorem scaled (hn : Room n) (selected : CostTrain.Selected n q v) :
    (10 : ℝ)^90 * (n : ℝ)^((v.delta : ℝ)/100 - 0.56) ≤ q.r := by
  have root : (1000 : ℝ) ≤ √(log n) :=
    Real.le_sqrt_of_sq_le (by linarith only [hn.long])
  have huge : (10 : ℝ)^90 ≤ exp (√(log n)) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_exp, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10), root]
  exact (mul_le_mul_of_nonneg_right huge (rpow_pos_of_pos hn.pos _).le).trans selected.2.1

theorem big (hn : Room n) (selected : CostTrain.Selected n q v) : (10 : ℝ)^90 ≤ q.r :=
  (le_mul_of_one_le_right (by norm_num)
    (Real.one_le_rpow hn.one.le (sub_nonneg.mpr (range selected).1))).trans (scaled hn selected)

theorem powers (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (selected : CostTrain.Selected n q v) :
    ∀ l : ℕ, 0 < l → l ≤ 10000 * ⌊(n : ℝ)^((v.delta : ℝ)/100)⌋₊ →
      WalkStabiliser.len (WalkState.metric z (OnAlt.ordinary hn gen)) (u^l) ≤ q.r / 10^80 := by
  intro l _ hl
  have hc : 0 < (cutoff n : ℝ) := by exact_mod_cast cutoff_pos hn
  have hc1 : 1 ≤ (cutoff n : ℝ) := Nat.one_le_cast.mpr (cutoff_pos hn)
  have cf : (n : ℝ)^(0.56 : ℝ) ≤ 2 * (cutoff n : ℝ) := by
    unfold cutoff at hc1 ⊢
    linarith only [Nat.lt_floor_add_one ((n : ℝ)^(0.56 : ℝ)), hc1]
  let d := (v.delta : ℝ) / 100 - 0.56
  have base : 1 ≤ (n : ℝ)^d := Real.one_le_rpow hn.one.le (sub_nonneg.mpr (range selected).1)
  have cast : (l : ℝ) ≤ 10000 * (⌊(n : ℝ)^((v.delta : ℝ)/100)⌋₊ : ℝ) := by exact_mod_cast hl
  have bound : (l : ℝ) / cutoff n ≤ 20000 * (n : ℝ)^d := by
    rw [div_le_iff₀ hc]
    apply cast.trans
    apply (mul_le_mul_of_nonneg_left
      (Nat.floor_le (rpow_pos_of_pos hn.pos ((v.delta : ℝ)/100)).le)
      (show (0 : ℝ) ≤ 10000 by norm_num)).trans
    have product : (n : ℝ)^d * (n : ℝ)^(0.56 : ℝ) = (n : ℝ)^((v.delta : ℝ)/100) := by
      rw [← Real.rpow_add hn.pos, show d + 0.56 = (v.delta : ℝ)/100 by unfold d; ring]
    rw [← product]
    linarith only [mul_le_mul_of_nonneg_left cf (rpow_pos_of_pos hn.pos d).le]
  apply (WalkSeed.cheap hn seed gen l).trans
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (scaled hn selected)
  change _ ≤ 10^90 * (n : ℝ)^d
  linarith only [base, bound]

end Six.WalkTrainPower

#print axioms Six.WalkTrainPower.delta
#print axioms Six.WalkTrainPower.big
#print axioms Six.WalkTrainPower.powers
