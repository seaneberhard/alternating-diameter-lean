import Six.BlockStep

/-!
# Integrated radius growth

Paper.tex 2751–2779 and 3244–3267. A run consists of whole power blocks
inside one interval with fixed parameters. The last block may cross the
endpoint, and may double the radius multiplier when the block type changes.
-/

namespace Six.Block

open Real BlockNext BlockPhi

noncomputable section

/-- One block, including the ceiling at each power. -/
def Advance (r : Fin 4) (L ρ x y : ℝ) : Prop :=
  ∃ t : ℕ → ℕ, 0 < t (d r) ∧ x = level L (t (d r)) ∧
    Powers r ρ x t ∧ y = level L (t (M r))

/-- A finite succession of blocks with multiplier S. -/
inductive Run (r : Fin 4) (L ρ x s : ℝ) : ℝ → ℝ → Prop where
  | start : Run r L ρ x s x s
  | more {y z t} (past : Run r L ρ x s y t) (next : Advance r L ρ y z) :
      Run r L ρ x s z (S r * t)

/-- An interval of the table, possibly skipped. The terminal multiplier
is S or 2S. No upper bound on the terminal level z is required. -/
inductive Row (r : Fin 4) (L ρ h x s : ℝ) : ℝ → ℝ → Prop where
  | skip : Row r L ρ h x s x s
  | last {y z t} (j : Fin 4) (past : Run r L ρ x s y t)
      (hy : y < h) (next : Advance r L ρ y z) :
      Row r L ρ h x s z (scale r j * t)

variable {r : Fin 4} {L ρ l h x y s t δ : ℝ}

theorem run_bound (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ)
    (hx : 0 < x) (hs : 0 < s) (run : Run r L ρ x s y t) :
    x ≤ y ∧ 0 < t ∧ log t / L ≤ log s / L +
      C r * ρ * (phi (cutoff r ρ) y - phi (cutoff r ρ) x) := by
  induction run with
  | start => exact ⟨le_rfl, hs, by simp⟩
  | @more y z t past next ih =>
    obtain ⟨u, hu, hy, hp, rfl⟩ := next
    obtain ⟨hxy, ht, hcost⟩ := ih
    obtain ⟨hstep, hprice⟩ := step hL hρ (hx.trans_le hxy) hy hu hp
    refine ⟨hxy.trans hstep.le, mul_pos (S_pos r) ht, ?_⟩
    rw [Real.log_mul (S_pos r).ne' ht.ne', add_div]
    linarith only [hcost, hprice]

theorem log_scale_le (i j : Fin 4) : log (scale i j) ≤ 5 := by
  unfold scale
  split
  · linarith only [log_S_le i]
  · rw [Real.log_mul (by norm_num) (S_pos i).ne']
    linarith only [Real.log_two_lt_d9, log_S_le i]

theorem cutoff_lower (i : Fin 4) (hρ : 0.5 ≤ ρ) : 0.01 ≤ cutoff i ρ := by
  fin_cases i <;> norm_num [cutoff, B] <;> linarith

theorem C_le (i : Fin 4) : C i ≤ 2 := by fin_cases i <;> norm_num [C]

/-- This also covers the first interval when the actual starting exponent
falls short of the tabulated left endpoint by at most δ. -/
theorem row_bound (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ) (hρ' : ρ ≤ 1)
    (hl : 0.01 ≤ l) (hlh : l ≤ h) (hx : 0.01 ≤ x) (hs : 0 < s)
    (hδ : 0 ≤ δ) (hleft : l - x ≤ δ) (row : Row r L ρ h x s y t) :
    x ≤ y ∧ 0 < t ∧ log t / L ≤ log s / L +
      C r * ρ * (phi (cutoff r ρ) h - phi (cutoff r ρ) l) + 5 / L + 200 * δ := by
  have hL' : 0 < L := by linarith only [hL]
  have hw := mul_pos (C_pos r) (show 0 < ρ by linarith only [hρ])
  have ha : (0 : ℝ) < 0.01 := by norm_num
  have hc := cutoff_lower r hρ
  cases row with
  | skip =>
    refine ⟨le_rfl, hs, ?_⟩
    have hphi := sub_nonneg.mpr (phi_mono (ha.trans_le hc) (ha.trans_le hl) hlh)
    linarith only [mul_nonneg hw.le hphi, hδ, show 0 < 5/L by positivity]
  | @last z w u j past hz next =>
    obtain ⟨hxz, hu, hcost⟩ := run_bound hL hρ (ha.trans_le hx) hs past
    have hz' := (ha.trans_le hx).trans_le hxz
    obtain ⟨v, hv, he, hp, rfl⟩ := next
    have hzw := (step hL hρ hz' he hv hp).1
    refine ⟨hxz.trans hzw.le, mul_pos (scale_pos r j) hu, ?_⟩
    have hphi := phi_mono (ha.trans_le hc) hz' hz.le
    have herr := phi_error ha hc hx hl hδ hleft
    rw [show δ / 0.01 = 100 * δ by ring] at herr
    have ht : C r * ρ ≤ 2 :=
      (mul_le_of_le_one_right (C_pos r).le hρ').trans (C_le r)
    have hpay := mul_le_mul_of_nonneg_right ht hδ
    have hprice := div_le_div_of_nonneg_right (log_scale_le r j) hL'.le
    rw [Real.log_mul (scale_pos r j).ne' hu.ne', add_div]
    linarith only [hcost, hprice, hpay, mul_le_mul_of_nonneg_left hphi hw.le,
      mul_le_mul_of_nonneg_left herr hw.le]

theorem row_exact (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ) (hρ' : ρ ≤ 1)
    (hl : 0.01 ≤ l) (hlh : l ≤ h) (hlx : l ≤ x) (hs : 0 < s)
    (row : Row r L ρ h x s y t) :
    log t / L ≤ log s / L +
      C r * ρ * (phi (cutoff r ρ) h - phi (cutoff r ρ) l) + 5 / L := by
  simpa using (row_bound hL hρ hρ' hl hlh (hl.trans hlx) hs le_rfl
    (sub_nonpos.mpr hlx) row).2.2

end

end Six.Block
