import Six.BlockNext
import Six.BlockGain
import Six.BlockPhi
import Six.BlockLog

/-! The integrated cost in paper.tex 2751–2779 and 3244–3267. -/

namespace Six.Block

open Real BlockNext BlockHarm BlockPhi

noncomputable section

def cutoff (r : Fin 4) (ρ : ℝ) := B r * ρ / 0.499
def beta (r : Fin 4) (ρ x : ℝ) := min (0.499 * x / ρ) (B r)
def level (L : ℝ) (t : ℕ) := log t / L

def Powers (r : Fin 4) (ρ x : ℝ) (t : ℕ → ℕ) : Prop :=
  ∀ i, d r ≤ i → i < M r →
    t (i + 1) = ⌈(1 + beta r ρ x / ((i : ℝ) + 1)) * (t i : ℝ)⌉₊

theorem cutoff_pos {ρ : ℝ} (r : Fin 4) (hρ : 0 < ρ) : 0 < cutoff r ρ :=
  div_pos (mul_pos (B_pos r) hρ) (by norm_num)

theorem beta_eq {ρ : ℝ} (r : Fin 4) (x : ℝ) (hρ : 0 < ρ) :
    beta r ρ x = 0.499 / ρ * min x (cutoff r ρ) := by
  have hp : 0 ≤ 0.499 / ρ := by positivity
  rw [mul_min_of_nonneg _ _ hp, beta, cutoff]
  congr 1 <;> field_simp

theorem log_S_pos (r : Fin 4) : 0 < log (S r) := by
  apply Real.log_pos
  fin_cases r <;> norm_num [S]

theorem log_S_le (r : Fin 4) : log (S r) ≤ 4 := by
  fin_cases r
  · exact BlockLog.first.trans (by norm_num)
  · exact BlockLog.second.trans (by norm_num)
  · exact BlockLog.third.trans (by norm_num)
  · exact BlockLog.fourth.trans (by norm_num)

theorem one_le_C (r : Fin 4) : 1 ≤ C r := by fin_cases r <;> norm_num [C]

/-- All four parameter sets have enough slack to absorb the error from
integrating the left rectangle. -/
theorem gain_margin (r : Fin 4) :
    1.00005 * log (S r) ≤ C r * 0.499 * gain (d r) (M r) (B r) := by
  fin_cases r
  · change 1.00005 * log 32.22 ≤ 1.005 * 0.499 * gain 128 131072 0.0482
    have g := BlockGain.gain_lower (d := 128) (M := 131072) (B := 0.0482)
      (by decide) (by decide) (by norm_num)
    rw [show ((131072 : ℕ) : ℝ) / (128 : ℕ) = 2^10 by norm_num, Real.log_pow] at g
    norm_num at g
    linarith only [g, Real.log_two_gt_d9, BlockLog.first]
  · change 1.00005 * log 4.04 ≤ 1.015 * 0.499 * gain 32 512 0.056
    have g := BlockGain.gain_lower (d := 32) (M := 512) (B := 0.056)
      (by decide) (by decide) (by norm_num)
    rw [show ((512 : ℕ) : ℝ) / (32 : ℕ) = 2^4 by norm_num, Real.log_pow] at g
    norm_num at g
    linarith only [g, Real.log_two_gt_d9, BlockLog.second]
  · change 1.00005 * log 2.9 ≤ 1.055 * 0.499 * gain 8 64 0.0631
    linarith only [BlockGain.gain_third, Real.log_two_gt_d9, BlockLog.third]
  · change 1.00005 * log 2.55 ≤ 1.113 * 0.499 * gain 4 24 0.0696
    linarith only [BlockGain.gain_fourth, BlockLog.fourth]

/-- The comparison also holds when x and y straddle the cutoff. -/
private theorem covered {c x y q w : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hq : 0 < q) (hw : 0 < w)
    (hsmall : 1.00005 * q ≤ 0.00005 * w)
    (hstep : 1.00005 * q * min x c ≤ w * (y - x)) :
    x < y ∧ q ≤ w * (phi c y - phi c x) := by
  have hm := lt_min hx hc
  have hpos : 0 < y - x :=
    pos_of_mul_pos_right ((mul_pos (by positivity) hm).trans_le hstep) hw.le
  have hxy := sub_pos.mp hpos
  have hmin : min y c ≤ min x c + (y - x) := by
    rcases le_total x c with h | h
    · rw [min_eq_left h]
      exact (min_le_left y c).trans (by linarith)
    · rw [min_eq_right h]
      exact (min_le_right y c).trans (le_add_of_nonneg_right hpos.le)
  have hp : q * min y c ≤ w * (y - x) := by
    have a := mul_le_mul_of_nonneg_left hmin hq.le
    have b := mul_le_mul_of_nonneg_right hsmall hpos.le
    linarith only [a,b,hstep]
  refine ⟨hxy, ?_⟩
  calc
    q ≤ w * ((y - x) / min y c) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (lt_min (hx.trans hxy) hc)).2 hp
    _ ≤ _ := mul_le_mul_of_nonneg_left (phi_lower hc hx hxy.le) hw.le

theorem step {r : Fin 4} {L ρ x : ℝ} {t : ℕ → ℕ}
    (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ) (hx : 0 < x)
    (hstart : x = level L (t (d r))) (ht : 0 < t (d r)) (hp : Powers r ρ x t) :
    x < level L (t (M r)) ∧
    log (S r) / L ≤ C r * ρ *
      (phi (cutoff r ρ) (level L (t (M r))) - phi (cutoff r ρ) x) := by
  have hL' : 0 < L := by linarith only [hL]
  have hρ' : 0 < ρ := by linarith only [hρ]
  have hw := mul_pos (C_pos r) hρ'
  apply covered (cutoff_pos r hρ') hx (div_pos (log_S_pos r) hL') hw
  · rw [← mul_div_assoc, div_le_iff₀ hL']
    have hw' : 0.5 ≤ C r * ρ := hρ.trans (le_mul_of_one_le_left hρ'.le (one_le_C r))
    linarith only [log_S_le r, mul_le_mul hw' hL (by norm_num) hw.le]
  · have hb : 0 ≤ beta r ρ x :=
      le_min (by positivity) (B_pos r).le
    have hgr := block_growth_ceil (d_lt_M r).le hb (min_le_right _ _) ht hp
    rw [beta_eq r x hρ'] at hgr
    have hmin := lt_min hx (cutoff_pos r hρ')
    calc
      _ = 1.00005 * log (S r) * min x (cutoff r ρ) / L := by ring
      _ ≤ C r * 0.499 * gain (d r) (M r) (B r) * min x (cutoff r ρ) / L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (gain_margin r) hmin.le) hL'.le
      _ = C r * ρ * ((0.499 / ρ * min x (cutoff r ρ) *
          gain (d r) (M r) (B r)) / L) := by field_simp
      _ ≤ C r * ρ * ((log (t (M r)) - log (t (d r))) / L) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgr hL'.le) hw.le
      _ = _ := by rw [sub_div, hstart]; rfl

end

end Six.Block
