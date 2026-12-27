import KerError
import JoinVariation
import JoinedLines
import JoinSparsity
import JoinBounds
import JoinMass
import LeftMix

/-!
# Joining sparse arrays in the repeated-grid argument

In §5 pick m below the limiting weight of the positive part on a sparse
subsequence. With τ = n^(β-1) and β > 1/2, the support fraction (A/τ)^2/n
tends to zero. The input budget depends only on m, A and the requested
output accuracy ε. To compose twice, use the second input budget as the
first output accuracy.
-/

noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.JoinStep
open Diameter250.Faster.Independent.Core

def scale (m A ε : ℝ) : ℝ := min ε (m ^ 2 / 2) / (8 * A ^ 2)

def budget (m A ε : ℝ) : ℝ := 2 * A * scale m A ε ^ 2

variable {m A ε : ℝ}

theorem scale_pos (hm : 0 < m) (hA : 1 ≤ A) (he : 0 < ε) :
    0 < scale m A ε := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  unfold scale
  exact div_pos (lt_min he (by positivity)) (by positivity)

theorem budget_pos (hm : 0 < m) (hA : 1 ≤ A) (he : 0 < ε) :
    0 < budget m A ε := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  exact mul_pos (by positivity) (pow_pos (scale_pos hm hA he) 2)

/-- The bound for the relabelling error pays for the mass loss as well. -/
theorem pay {d v : ℝ} (hm : 0 < m) (hA : 1 ≤ A) (he : 0 < ε)
    (hd : d ≤ budget m A ε)
    (hv : v ≤ 2 * (scale m A ε * A) + d / scale m A ε) :
    2 * A * v ≤ min ε (m ^ 2 / 2) := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have ht := scale_pos hm hA he
  have div : d / scale m A ε ≤ 2 * A * scale m A ε := by
    rw [div_le_iff₀ ht]
    simpa only [budget, sq, mul_assoc] using hd
  calc
    _ ≤ 2 * A * (2 * (scale m A ε * A) + 2 * A * scale m A ε) :=
      mul_le_mul_of_nonneg_left (hv.trans (add_le_add le_rfl div)) (by positivity)
    _ = (8 * A ^ 2) * scale m A ε := by ring
    _ = min ε (m ^ 2 / 2) := mul_div_cancel₀ _ (by positivity : 8 * A ^ 2 ≠ 0)

variable {n : ℕ} {P : Type} [Fintype P] [DecidableEq P] [NeZero n]
  {B S : Finset (Babai.Alt.A n)} {μ : Babai.Law B} {R τ : ℝ} {X : Arr P n}

omit [NeZero n] in
/-- Transport a pointwise inequality through both expectations. -/
private theorem sum_mono {q : ℝ} {f g : Babai.Alt.A n → ℝ}
    (h : ∀ u, f u ≤ q * g u) :
    (words S R).ex f + μ.mean f ≤ q * ((words S R).ex g + μ.mean g) := by
  rw [mul_add]
  apply add_le_add
  · rw [← Law.ex_const_mul]
    exact Law.ex_mono _ h
  · rw [← smul_eq_mul q (μ.mean g), ← map_smul]
    exact μ.mono fun u _ => h u

/-- Joining preserves raw mass and the line and error estimates even
when (A/τ)^2/n is large. The support condition can be deferred until
the last join if the intermediate positive parts still carry mass. -/
theorem join_controls (hn : Room n) (hmix : μ.Mixes (Tuples n 2) (precision n 2))
    (c : P) (hm : 0 < m) (hA : 1 ≤ A) (he : 0 < ε) (ht : 0 < τ)
    (hl : lines X A) (hw : m ≤ weight (ker X τ))
    (hd : (words S R).ex (err X) + μ.mean (err X) ≤ budget m A ε) :
    let Y := more c X τ
    lines Y (A^2) ∧ m^2 / 2 ≤ mass Y ∧
      centre Y ≤ (A / τ)^2 / (n : ℝ) * mass Y ∧
      (words S R).ex (err Y) + μ.mean (err Y) ≤ ε := by
  have ha : 0 ≤ A := zero_le_one.trans hA
  have hp := scale_pos hm hA he
  have bound := JoinBounds.mass_le hl
  have hwords := KerError.words_ker (τ := τ) bound hp S R
  have hlaw := KerError.law_ker (τ := τ) bound hp μ
  have herr := JoinVariation.err_more c hl ht ha
  let H := ker X τ
  let V := (words S R).ex (variation H) + μ.mean (variation H)
  have hv : V ≤ 2 * (scale m A ε * A) +
      ((words S R).ex (err X) + μ.mean (err X)) / scale m A ε := by
    rw [two_mul, add_div, add_add_add_comm]
    exact add_le_add hwords hlaw
  have cost := pay hm hA he hd hv
  have cost₂ := cost.trans (min_le_right _ _)
  have vpos : 0 ≤ (words S R).ex (variation H) :=
    Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ht₂ : 2 * μ.mean (variation H) ≤ 2 * V :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left vpos) (by norm_num)
  have hmass : m^2 / 2 ≤ mass (more c X τ) := by
    have hj := JoinMass.weight_sq_le c hl ht ha
    have u := LeftMix.left_mix (H := ker X τ) hn hmix
    have loss := mul_le_mul_of_nonneg_left (u.trans ht₂) ha
    linarith only [hj, pow_le_pow_left₀ hm.le hw 2, loss, cost₂]
  exact ⟨JoinedLines.lines_more c hl ht ha, hmass, JoinSparsity.centre_more c hl ht ha,
    (sum_mono herr).trans (cost.trans (min_le_left _ _))⟩

/-- One composition with no restriction on the number of free inputs.
The centre estimate is included separately for iterating the construction. -/
theorem join_step (hn : Room n) (hmix : μ.Mixes (Tuples n 2) (precision n 2))
    (c : P) (hm : 0 < m) (hA : 1 ≤ A) (he : 0 < ε) (ht : 0 < τ)
    (hl : lines X A) (hw : m ≤ weight (ker X τ))
    (hs : (A / τ)^2 / (n : ℝ) ≤ 1/2)
    (hd : (words S R).ex (err X) + μ.mean (err X) ≤ budget m A ε) :
    let Y := more c X τ
    lines Y (A^2) ∧ m^2 / 4 ≤ mass Y - centre Y ∧
      centre Y ≤ (A / τ)^2 / (n : ℝ) * A^2 ∧
      (words S R).ex (err Y) + μ.mean (err Y) ≤ ε := by
  obtain ⟨hy, hmass, hcen, hyerr⟩ := join_controls hn hmix c hm hA he ht hl hw hd
  have h0 : 0 ≤ mass (more c X τ) := (by positivity : 0 ≤ m^2/2).trans hmass
  refine ⟨hy, ?_, ?_, hyerr⟩
  · have hhalf := hcen.trans (mul_le_mul_of_nonneg_right hs h0)
    linarith only [hhalf, hmass]
  · exact hcen.trans (mul_le_mul_of_nonneg_left (JoinBounds.mass_le hy) (by positivity))


end Diameter250.Faster.Independent.JoinStep
end
