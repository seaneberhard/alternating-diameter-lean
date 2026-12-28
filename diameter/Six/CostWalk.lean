import Six.Block
import Six.CostSchedule

/-!
The scheduled tests with rounded tuple levels, paper.tex 2741–2779 and 3244–3299.
The invariant Q uses the actual level (log of tuple size divided by L) and
the actual radius. Each advance carries Q over one block. An interval may take
many blocks, and an advance may skip several intervals.
-/

namespace Six.CostWalk

open Real BlockNext CostBounds
noncomputable section

/-- The last block also applies at and beyond the terminal level. -/
def index (x : ℝ) : Fin 4 :=
  if x < 0.055 then 0 else if x < 0.065 then 1 else if x < 0.075 then 2 else 3

theorem index_mono : Monotone index := by
  intro x y h
  unfold index
  split_ifs <;> first | decide | linarith

/-- One surviving block. The test can use the certified routing parameters
and a radius allowance of 0.00002 in the exponent. -/
def Progress (Q : ℝ → ℝ → Prop) (L : ℝ) : Prop :=
  ∀ {x s u ρ e d lam W σ : ℝ}, Q x s → 0 < s → 0.01 ≤ x →
    Limits x 0.125 u ρ e → CostRoute.Valid e d lam u W →
    0.71865 ≤ σ → σ < 2.011 → log s / L ≤ σ + 0.00002 →
    displacement σ (fee ρ) u W < 2.52 →
    1.626 + displacement σ (fee ρ) u W + CostOpening.P u < 6.218 →
    ∃ y, Block.Advance (index x) L ρ x y ∧ Q y (scale (index x) (index y) * s)

/-- Rounding at the two starts. -/
def Start (Q : ℝ → ℝ → Prop) (L : ℝ) : Prop :=
  ∃ x s, Q x s ∧ 0 < s ∧
    ((0.0158 - 0.000000001 ≤ x ∧ log s / L ≤ 0.71865 + 0.00001) ∨
      (0.04795 - 0.000000001 ≤ x ∧ log s / L ≤ 1.326 + 0.00001))

variable {Q : ℝ → ℝ → Prop} {r : Fin 4} {L ρ x y s t h l : ℝ}

private theorem recover {m : ℕ} (hm : 0 < m) (hL : 0 < L) :
    exp (Block.level L m * L) = (m : ℝ) := by
  rw [Block.level, div_mul_cancel₀ _ hL.ne', exp_log (by positivity)]

/-- Each advance increases the underlying integer tuple length by at least one. -/
theorem increase (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ) (hx : 0 < x)
    (step : Block.Advance r L ρ x y) :
    x < y ∧ exp (x * L) + 1 ≤ exp (y * L) := by
  have hp : 0 < L := by linarith
  obtain ⟨u, hu, rfl, hs, rfl⟩ := step
  have hxy := (Block.step hL hρ hx rfl hu hs).1
  have hm : 0 < u (M r) := by
    by_contra! hm
    have hy := hx.trans hxy
    simp [Block.level, Nat.eq_zero_of_le_zero hm] at hy
  have strict := exp_lt_exp.mpr (mul_lt_mul_of_pos_right hxy hp)
  rw [recover hu hp, recover hm hp] at strict ⊢
  have hnat : u (d r) < u (M r) := by exact_mod_cast strict
  exact ⟨hxy, by exact_mod_cast (Nat.add_one_le_of_lt hnat)⟩

/-- A prefix that is still below its endpoint is itself a row with no
extra doubling on its final block. -/
private theorem prefix_row (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ) (hx : 0 < x)
    (hs : 0 < s) (past : Block.Run r L ρ x s y t) (hy : y < h) :
    Block.Row r L ρ h x s y t := by
  cases past with
  | start => exact .skip
  | more past step =>
    have hm := (Block.run_bound hL hρ hx hs past).1
    have hz := (increase hL hρ (hx.trans_le hm) step).1.trans hy
    simpa only [scale, ite_true] using Block.Row.last r past hz step

/-- Iterate at a fixed threshold to the first crossing. The integer increase
ensures termination even if no uniform lower bound on level increments is supplied. -/
private theorem cross (hL : 200000 ≤ L) (hρ : 0.5 ≤ ρ) (hx : 0 < x)
    (hs : 0 < s) (start : Q x s)
    (same : ∀ y, x ≤ y → y < h → index y = r)
    (next : ∀ {y t}, Block.Run r L ρ x s y t → y < h → Q y t →
      ∃ z, Block.Advance r L ρ y z ∧ Q z (scale r (index z) * t)) :
    ∃ z v, h ≤ z ∧ Q z v ∧ Block.Row r L ρ h x s z v := by
  rcases le_or_gt h x with hi | hi
  · exact ⟨x, s, hi, start, .skip⟩
  by_contra none
  have long (n : ℕ) :
      ∃ y t, y < h ∧ Q y t ∧ Block.Run r L ρ x s y t ∧ (n : ℝ) ≤ exp (y * L) := by
    induction n with
    | zero => exact ⟨x, s, hi, start, .start, by rw [Nat.cast_zero]; exact (exp_pos _).le⟩
    | succ n ih =>
      obtain ⟨y, t, hy, hQ, past, hn⟩ := ih
      obtain ⟨z, step, hzQ⟩ := next past hy hQ
      have hz : z < h := lt_of_not_ge fun hge =>
        none ⟨z, _, hge, hzQ, .last (index z) past hy step⟩
      have hxy := (Block.run_bound hL hρ hx hs past).1
      obtain ⟨hyz, hinc⟩ := increase hL hρ (hx.trans_le hxy) step
      rw [same z (hxy.trans hyz.le) hz, scale, ite_eq_left rfl] at hzQ
      refine ⟨z, _, hz, hzQ, .more past step, ?_⟩
      rw [Nat.cast_succ]
      exact (add_le_add_left hn _).trans hinc
  obtain ⟨n, hn⟩ := exists_nat_gt (exp (h * L))
  obtain ⟨y, _, hy, _, _, hlo⟩ := long n
  exact (hn.trans_le hlo).not_ge (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hy.le
    (by linarith only [hL])))

/-- Identify the block in use at each actual level in the interval. The only
allowed initial undershoot is in block zero. -/
private theorem stage_index {b c : ℝ} (st : Stage l h b c) (hl : l ≤ 0.04795 ∨ l ≤ x) :
    0.01 ≤ l ∧ h ≤ 0.125 ∧
    ∃ r, b = B r ∧ c = C r ∧ ∀ y, x ≤ y → y < h → index y = r := by
  rcases st with ⟨h₁, h₂, rfl, rfl⟩ | ⟨h₁, h₂, rfl, rfl⟩ |
    ⟨h₁, h₂, rfl, rfl⟩ | ⟨h₁, h₂, rfl, rfl⟩
  · refine ⟨by linarith, by linarith, 0, rfl, rfl, ?_⟩
    intro y _ hy
    simp only [index, ite_eq_left (hy.trans_le h₂)]
  · refine ⟨by linarith, by linarith, 1, rfl, rfl, ?_⟩
    intro y hx hy
    have h₃ := h₁.trans ((hl.resolve_left (by linarith)).trans hx)
    rw [index, ite_eq_right h₃.not_gt, ite_eq_left (hy.trans_le h₂)]
  · refine ⟨by linarith, by linarith, 2, rfl, rfl, ?_⟩
    intro y hx hy
    have h₃ := h₁.trans ((hl.resolve_left (by linarith)).trans hx)
    rw [index, ite_eq_right (show ¬ y < 0.055 by linarith),
      ite_eq_right h₃.not_gt, ite_eq_left (hy.trans_le h₂)]
  · refine ⟨by linarith, h₂, 3, rfl, rfl, ?_⟩
    intro y hx _
    have h₃ := h₁.trans ((hl.resolve_left (by linarith)).trans hx)
    rw [index, ite_eq_right (show ¬ y < 0.055 by linarith),
      ite_eq_right (show ¬ y < 0.065 by linarith), ite_eq_right h₃.not_gt]

/-- The same route works at every state before the next endpoint. In particular
the small loss in the first level is covered by the integer projection margin. -/
private theorem limits_at {u e : ℝ} (lim : Limits l h u ρ e)
    (buf : 0.0001601 ≤ l - u * e) (hl : l - x ≤ 0.000000001)
    (hy : x ≤ y) (hyh : y < h) (hh : h ≤ 0.125) : Limits y 0.125 u ρ e :=
  ⟨hyh.trans_le hh, lim.target, lim.cap, lim.rho_low, lim.rho_high, lim.e_low, lim.e_high,
    lim.supply, by linarith only [buf, hl, hy], lim.error, lim.first, lim.second,
    lim.third, lim.fourth, lim.supply_margin⟩

/-- Cover a whole interval, charging one endpoint factor whether or not
the last block skips further thresholds. -/
theorem interval {a b δ ε : ℝ} (hL : 200000 ≤ L) (progress : Progress Q L)
    (edge : CostSchedule.Buffered l a h b)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 0.000000001) (hle : l ≤ 0.04795 ∨ l ≤ x)
    (hlx : l - x ≤ δ) (hx : 0.01 ≤ x) (hs : 0 < s) (start : Q x s)
    (hs₀ : log s / L ≤ a + ε) (budget : ε + 5 / L + 200 * δ ≤ 0.00002) :
    ∃ y t, h ≤ y ∧ 0 < t ∧ log t / L ≤ b + (ε + 5 / L + 200 * δ) ∧ Q y t := by
  obtain ⟨u, ρ, e, d, lam, W, B₀, C₀, gap, stage, lim, valid, ha, hb,
    cost, disp, price⟩ := edge
  obtain ⟨hl, hh, r, rfl, rfl, same⟩ := stage_index stage hle
  have hlh := lim.order.le
  have hρ : 0.5 ≤ ρ := by linarith only [lim.rho_low]
  have hρ' : ρ ≤ 1 := by linarith only [lim.rho_high]
  have hρ₀ : 0 < ρ := by linarith only [hρ]
  have hx₀ : 0 < x := by linarith only [hx]
  have hinc := BlockPhi.phi_mono (Block.cutoff_pos r hρ₀)
    (show 0 < l by linarith only [hl]) hlh
  have hb₀ : 0.71865 ≤ b :=
    ha.trans ((le_add_of_nonneg_right (mul_nonneg (mul_pos (C_pos r) hρ₀).le
      (sub_nonneg.mpr hinc))).trans cost)
  have upper {y t : ℝ} (row : Block.Row r L ρ h x s y t) :
      0 < t ∧ log t / L ≤ b + (ε + 5 / L + 200 * δ) := by
    obtain ⟨_, ht, hu⟩ := Block.row_bound hL hρ hρ' hl hlh hx hs hδ hlx row
    refine ⟨ht, ?_⟩
    unfold Block.cutoff at hu
    linarith only [hu, hs₀, cost]
  have next {y t : ℝ} (past : Block.Run r L ρ x s y t) (hy : y < h) (hQ : Q y t) :
      ∃ z, Block.Advance r L ρ y z ∧ Q z (scale r (index z) * t) := by
    have hxy := (Block.run_bound hL hρ hx₀ hs past).1
    obtain ⟨ht, hu⟩ := upper (prefix_row hL hρ hx₀ hs past hy)
    have hy_lim := limits_at lim gap (hlx.trans hδ') hxy hy hh
    have go := progress hQ ht (hx.trans hxy) hy_lim valid hb₀ hb
      (hu.trans (add_le_add_right budget _)) disp price
    rwa [same y hxy hy] at go
  obtain ⟨y, t, hy, hQ, row⟩ := cross hL hρ hx₀ hs start same next
  obtain ⟨ht, hu⟩ := upper row
  exact ⟨y, t, hy, ht, hu, hQ⟩

/-- Run the certificate. Only the initial interval can require a charge for
undershooting the left endpoint. All subsequent intervals start at or above it. -/
theorem followList {δ ε : ℝ} (hL : 200000 ≤ L) (progress : Progress Q L)
    (rows : List CostSchedule.Row) {l a : ℕ} (ok : CostSchedule.run rows l a = true)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 0.000000001) (hle : (l:ℝ)/100000 ≤ 0.04795 ∨ (l:ℝ)/100000 ≤ x)
    (hlx : (l:ℝ)/100000 - x ≤ δ) (hx : 0.01 ≤ x) (hs : 0 < s) (start : Q x s)
    (hs₀ : log s / L ≤ (a:ℝ)/1000000000 + ε)
    (budget : ε + rows.length * (5 / L) + 200 * δ ≤ 0.00002) :
    ∃ y t, 0.125 ≤ y ∧ 0 < t ∧ log t / L ≤ 2.011 + 0.00002 ∧ Q y t := by
  induction rows generalizing l a x s δ ε with
  | nil =>
    rw [CostSchedule.run] at ok
    obtain ⟨rfl, ha⟩ := of_decide_eq_true ok
    norm_num at hle budget
    rify at ha
    exact ⟨x, s, by linarith only [hle], hs,
      by linarith only [budget, hδ, hs₀, ha], start⟩
  | cons row rows ih =>
    rw [CostSchedule.run, Bool.and_eq_true] at ok
    have hp : 0 < L := by linarith only [hL]
    have slope : 0 ≤ (rows.length:ℝ) * (5/L) := by positivity
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul] at budget
    have first : ε + 5 / L + 200 * δ ≤ 0.00002 := by linarith only [budget, slope]
    have edge := CostSchedule.Row.buffered ok.1
    obtain ⟨y, t, hy, ht, hu, hQ⟩ := interval hL progress edge hδ hδ' hle hlx hx hs start hs₀ first
    have hy₀ : 0.01 ≤ y := by
      obtain ⟨_, _, _, _, _, _, _, _, _, stage, lim, _⟩ := edge
      exact (stage_index stage hle).1.trans (lim.order.le.trans hy)
    exact ih ok.2 (δ := 0) le_rfl (by norm_num) (.inr hy) (sub_nonpos.mpr hy)
      hy₀ ht hQ hu (by linarith only [budget])

/-- Apply all 184 intervals or the shorter 120-interval schedule. -/
theorem follow (Q : ℝ → ℝ → Prop) {L : ℝ} (hL : 100000000 ≤ L)
    (advance : Progress Q L) (start : Start Q L) :
    ∃ y t, 0.125 ≤ y ∧ 0 < t ∧ log t / L ≤ 2.011 + 0.00002 ∧ Q y t := by
  have hL' : 200000 ≤ L := by linarith only [hL]
  have tiny : 5 / L ≤ 0.00000005 := by
    apply (div_le_iff₀ (by linarith only [hL] : 0 < L)).2
    linarith only [hL]
  obtain ⟨x, s, hQ, hs, ⟨hx, hcost⟩ | ⟨hx, hcost⟩⟩ := start
  · refine followList hL' advance _ CostSchedule.full_verified.2
      (δ := 0.000000001) (ε := 0.00001) (by norm_num) le_rfl (.inl (by norm_num)) ?_
      (by linarith only [hx]) hs hQ ?_ ?_
    · norm_num; linarith only [hx]
    · norm_num at hcost ⊢; exact hcost
    · rw [CostSchedule.full_verified.1]
      norm_num; linarith only [tiny]
  · refine followList hL' advance _ CostSchedule.second_verified.2
      (δ := 0.000000001) (ε := 0.00001) (by norm_num) le_rfl (.inl (by norm_num)) ?_
      (by linarith only [hx]) hs hQ ?_ ?_
    · norm_num; linarith only [hx]
    · norm_num at hcost ⊢; exact hcost
    · rw [CostSchedule.second_verified.1]
      norm_num; linarith only [tiny]

end
end Six.CostWalk
