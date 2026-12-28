import Six.TrainingPeak
import Six.TrainingLayers
import Six.PromotionVolume

/-!
# Lower bound for the logarithmic volume in training

Paper.tex, lines 1449–1451 and 1492–1500. Apply the list estimate on the
whole alphabet, retaining only the first start n factors of the tuple
count. This controls the additive losses even at the initial scale.
-/

noncomputable section
namespace Six.WalkTrainLower

open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
open Six.WalkState Six.CostSaving Six.Training

variable {n k t : ℕ} {z : OnAlt.Vector n k} {ord : Ordinary (A n)} {q : State}

/-- Each of the retained factors is at least n / 2. -/
theorem first_factors (hn : Room n) (lo : start n ≤ t) (hi : t ≤ n) :
    ((n:ℝ) / 2) ^ start n ≤ (n.descFactorial t : ℝ) := by
  have hs : 3 * start n ≤ n := hn.toLarge.spare
  have hhalf : (n:ℝ)/2 ≤ ((n + 1 - start n : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show n ≤ (n + 1 - start n) * 2 by omega)
  refine (pow_le_pow_left₀ (by positivity) hhalf (start n)).trans ?_
  have hfac : (n + 1 - start n) ^ start n ≤ n.descFactorial t := by
    refine (Nat.pow_sub_le_descFactorial n (start n)).trans ?_
    have hpos : 1 ≤ (n - start n).descFactorial (t - start n) :=
      Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right hi _)
    rw [← Nat.descFactorial_mul_descFactorial lo]
    exact le_mul_of_one_le_left (Nat.zero_le _) hpos
  exact_mod_cast hfac

theorem lower (hn : Room n) (good : Training.Good z ord q) :
    10 ^ 9 * log (n:ℝ) ^ 2 ≤ q.U := by
  obtain ⟨t, lo, hi, _, μ, _, short, energy, mixing⟩ := good.law
  let B := WalkStabiliser.ball (metric z ord) q.r
  have mass : 0.001 ≤ ∑ g ∈ B, μ.mass g :=
    (PromotionVolume.ball_mass good.size μ short energy).trans_eq (μ.pr_mem B)
  have hcard : 0 < (B.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1, WalkStabiliser.ball_one _ q.hr.le⟩)
  have lists (x : Fin t → Fin n) :
      ((Training.peak univ B x).card : ℝ) ≤ exp q.U := by
    have hu : q.U = log (B.card : ℝ) := good.vol
    rw [hu, exp_log hcard]
    apply Nat.cast_le.mpr
    exact (card_filter_le _ _).trans (card_image_le.trans card_image_le)
  have hcount := Training.count_peak hn hi mass mixing lists
  rw [card_univ, Fintype.card_fin] at hcount
  have hpos := hn.pos
  have h := log_le_log (by positivity) ((first_factors hn lo hi).trans hcount)
  rw [log_pow, log_div hpos.ne' (by norm_num), log_mul (by norm_num) (exp_pos _).ne',
    log_exp] at h
  have hlarge : (10:ℝ)^9 + 2000 ≤ log n - log 2 := by
    linarith only [hn.long, Real.log_two_lt_d9]
  have hsq : 1 ≤ log (n:ℝ) ^ 2 := one_le_pow₀ (by linarith only [hn.long])
  have hmul := mul_le_mul (start_sq n) hlarge (by positivity) (Nat.cast_nonneg _)
  linarith only [h, hmul, hsq, Real.log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]

end Six.WalkTrainLower
