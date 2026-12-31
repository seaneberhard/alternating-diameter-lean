import Formation.Step22
import Improved.BridgeBand
import Improved.FirstTransport
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Nat.Find
import Route.Step08

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CostWalk.lean -/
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
end

section
/- Six/BlockRound.lean -/
/-!
# Rounding in a power block

The recurrence starts at any index `d`, as in paper.tex, lines 2750–2777.
The same estimates apply to the remaining powers after the entropy test at
`2m` (lines 2810–2832). All error terms here are finite.
-/

namespace Six.BlockRound

noncomputable section
open Finset

def G (d M : ℕ) (B : ℝ) : ℝ :=
  ∏ i ∈ Ioc d M, (1 + B / (i : ℝ))

def H (d M : ℕ) : ℝ := ∑ i ∈ Ioc d M, 1 / (i : ℝ)

variable {d k M : ℕ} {B β : ℝ}

theorem G_one_le (d M : ℕ) (hB : 0 ≤ B) : 1 ≤ G d M B :=
  one_le_prod₀ fun i _ => le_add_of_nonneg_right (by positivity)

theorem G_split (hdk : d ≤ k) (hkM : k ≤ M) (B : ℝ) :
    G d M B = G d k B * G k M B :=
  (prod_Ioc_consecutive (fun i => 1 + B / (i : ℝ)) hdk hkM).symm

theorem G_succ (hdM : d ≤ M) (B : ℝ) :
    G d (M + 1) B = G d M B * (1 + B / ((M : ℝ) + 1)) := by
  unfold G
  rw [prod_Ioc_succ_top hdM, Nat.cast_add, Nat.cast_one]

theorem G_mono (hdk : d ≤ k) (hkM : k ≤ M) (hB : 0 ≤ B) :
    G d k B ≤ G d M B := by
  rw [G_split hdk hkM B]
  exact le_mul_of_one_le_right (zero_le_one.trans (G_one_le d k hB)) (G_one_le k M hB)

theorem G_le_exp (d M : ℕ) (hB : 0 ≤ B) : G d M B ≤ Real.exp (B * H d M) := by
  unfold G H
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => by positivity) ?_
  intro i _
  rw [← mul_div_assoc, mul_one, add_comm]
  exact Real.add_one_le_exp _

/-- One rounding unit at each step can be charged at the beginning of the block. -/
theorem block_upper_G {t : ℕ → ℝ} (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (ht : ∀ i, d ≤ i → i ≤ M → 0 ≤ t i)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) ≤ (1 + β / ((i : ℝ)+1)) * t i + 1) :
    t M ≤ G d M B * (t d + ((M - d : ℕ) : ℝ)) := by
  induction M, hdM using Nat.le_induction with
  | base => simp [G]
  | succ i hdi ih =>
    have hB := hb.trans hbB
    have hi := ih (fun j hj hj' => ht j hj (hj'.trans (Nat.le_succ i)))
      (fun j hj hj' => hstep j hj (Nat.lt_succ_of_lt hj'))
    have hfactor : 1 + β / ((i : ℝ)+1) ≤ 1 + B / ((i : ℝ)+1) :=
      add_le_add_right (div_le_div_of_nonneg_right hbB (by positivity)) _
    have hnext := G_one_le d (i+1) hB
    have he : ((i + 1 - d : ℕ) : ℝ) = ((i - d : ℕ) : ℝ) + 1 := by
      rw [Nat.succ_sub hdi, Nat.cast_succ]
    calc
      t (i+1) ≤ (1 + β / ((i : ℝ)+1)) * t i + 1 := hstep i hdi (Nat.lt_succ_self i)
      _ ≤ (1 + B / ((i : ℝ)+1)) * (G d i B * (t d + ((i - d : ℕ) : ℝ))) +
            G d (i+1) B :=
        add_le_add (mul_le_mul hfactor hi (ht i hdi (Nat.le_succ i)) (by positivity)) hnext
      _ = G d (i+1) B * (t d + ((i + 1 - d : ℕ) : ℝ)) := by
        rw [he, G_succ hdi]
        ring

theorem block_upper {t : ℕ → ℝ} (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (ht : ∀ i, d ≤ i → i ≤ M → 0 ≤ t i)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) ≤ (1 + β / ((i : ℝ)+1)) * t i + 1) :
    t M ≤ Real.exp (B * H d M) * (t d + ((M - d : ℕ) : ℝ)) :=
  (block_upper_G hdM hb hbB ht hstep).trans
    (mul_le_mul_of_nonneg_right (G_le_exp d M (hb.trans hbB))
      (add_nonneg (ht d le_rfl hdM) (by positivity)))

variable {t : ℕ → ℕ}

/-- The exact ceiling recursion, with the cap `B` allowed above the actual rate `β`. -/
theorem block_upper_G_ceil (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    (t M : ℝ) ≤ G d M B * ((t d : ℝ) + ((M - d : ℕ) : ℝ)) := by
  apply block_upper_G (t := fun i => (t i : ℝ)) hdM hb hbB (fun _ _ _ => by positivity)
  intro i hi hi'
  rw [hstep i hi hi']
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem block_upper_ceil (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    (t M : ℝ) ≤ Real.exp (B * H d M) * ((t d : ℝ) + ((M - d : ℕ) : ℝ)) :=
  (block_upper_G_ceil hdM hb hbB hstep).trans
    (mul_le_mul_of_nonneg_right (G_le_exp d M (hb.trans hbB)) (by positivity))

theorem block_mono_ceil (hdM : d ≤ M) (hb : 0 ≤ β)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    t d ≤ t M := by
  induction M, hdM using Nat.le_induction with
  | base => exact le_rfl
  | succ i hdi ih =>
    apply (ih (fun j hj hj' => hstep j hj (Nat.lt_succ_of_lt hj'))).trans
    rw [hstep i hdi (Nat.lt_succ_self i)]
    have h : (t i : ℝ) ≤ (⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊ : ℝ) :=
      (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (by positivity))).trans (Nat.le_ceil _)
    exact_mod_cast h

/-- For an interval endpoint crossed by this block, division by `log n` gives
a uniform finite bound on the overshoot (paper.tex, lines 3261–3268). -/
theorem block_overshoot_ceil (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (ht : 0 < t d)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    Real.log (t M) - Real.log (t d) ≤ B * H d M + (M : ℝ) := by
  have ht1 : 1 ≤ (t d : ℝ) := by exact_mod_cast ht
  have htd : 0 < (t d : ℝ) := by exact_mod_cast ht
  have htM : 0 < (t M : ℝ) := by exact_mod_cast ht.trans_le (block_mono_ceil hdM hb hstep)
  rw [sub_le_iff_le_add, Real.log_le_iff_le_exp htM, Real.exp_add, Real.exp_log htd,
    Real.exp_add, mul_assoc]
  apply (block_upper_ceil hdM hb hbB hstep).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    (t d : ℝ) + ((M - d : ℕ) : ℝ) ≤ (t d : ℝ) + (M : ℝ) :=
      add_le_add_right (Nat.cast_le.mpr (Nat.sub_le M d)) _
    _ ≤ ((M : ℝ) + 1) * (t d : ℝ) := by
      rw [add_mul, one_mul, add_comm]
      exact add_le_add_left (le_mul_of_one_le_right (by positivity) ht1) _
    _ ≤ Real.exp M * (t d : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) htd.le

/-- Uncompleted part of a block, with the rounding loss explicit. The proof
only uses the steps from `k` onwards. Take `k = 2*m` at the entropy test. -/
theorem block_ratio_ceil (hdk : d ≤ k) (hkM : k ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (ht : 0 < t M)
    (hstep : ∀ i, k ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    G d k B / G d M B - ((M - k : ℕ) : ℝ) / (t M : ℝ) ≤ (t k : ℝ) / (t M : ℝ) := by
  have hGt := zero_lt_one.trans_le (G_one_le d M (hb.trans hbB))
  have htM : 0 < (t M : ℝ) := by exact_mod_cast ht
  rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hGt htM, G_split hdk hkM B]
  apply (mul_le_mul_of_nonneg_left (block_upper_G_ceil hkM hb hbB hstep)
    (zero_le_one.trans (G_one_le d k (hb.trans hbB)))).trans
  exact le_of_eq (by ring)

end
end Six.BlockRound
end

section
/- Six/CostRounded.lean -/
/-!
The integer tuple schedules of paper.tex 2704–2708 and 2749–2758, with
the two new starts and the final target of lines 3238–3246.
-/

namespace Six.CostWalk

open Real BlockNext CostBounds
noncomputable section

/-- Tuple size at either start. -/
def initial (n : ℕ) (x : ℝ) := ⌊(n:ℝ)^x / (log (n:ℝ))^2⌋₊

variable {n k : ℕ} {x : ℝ}

/-- The integer floor and the divisor (log n)² cost less than 10⁻⁹ in the exponent. -/
theorem initial_bounds (hn : 1 < (n : ℝ)) (hl : 10^60 ≤ log (n:ℝ))
    (hlog : 10^18 * log (log (n:ℝ)) ≤ log (n:ℝ)) (hx : 0.01 ≤ x) :
    0 < initial n x ∧ x - 0.000000001 ≤ Block.level (log (n:ℝ)) (initial n x) ∧
      Block.level (log (n:ℝ)) (initial n x) ≤ x := by
  have hn' := zero_lt_one.trans hn
  have hp := log_pos hn
  have hfloor : (n:ℝ)^(x - 0.000000001) ≤ initial n x := by
    have h : 2 * (n:ℝ) ^ (x - 0.000000001) ≤ (n:ℝ)^x / (log (n:ℝ))^2 := by
      rw [le_div_iff₀ (by positivity), ← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_rpow hn', log_pow, log_rpow hn']
      push_cast
      linarith only [hl, hlog, log_two_lt_d9]
    have h₁ := one_le_rpow hn.le (show 0 ≤ x - 0.000000001 by linarith only [hx])
    unfold initial
    linarith only [h₁, h, Nat.lt_floor_add_one ((n:ℝ)^x / (log (n:ℝ))^2)]
  have hpos := (rpow_pos_of_pos hn' _).trans_le hfloor
  refine ⟨Nat.cast_pos.mp hpos, ?_, ?_⟩
  · rw [Block.level, le_div_iff₀ hp, ← log_rpow hn']
    exact log_le_log (by positivity) hfloor
  · rw [Block.level, div_le_iff₀ hp, ← log_rpow hn']
    apply log_le_log hpos
    exact (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^x / (log (n:ℝ))^2)).trans
      (div_le_self (by positivity) (one_le_pow₀ (by linarith only [hl])))

/-- Apply the rounding bound to either starting walk. -/
theorem start_of_floor {Q : ℝ → ℝ → Prop} (hn : 1 < (n:ℝ)) (hl : 10^60 ≤ log (n:ℝ))
    (hlog : 10^18 * log (log (n:ℝ)) ≤ log (n:ℝ))
    (h : Q (Block.level (log n) (initial n 0.0158)) ((n:ℝ)^(0.71865:ℝ)) ∨
      Q (Block.level (log n) (initial n 0.04795)) ((n:ℝ)^(1.326:ℝ))) :
    Start Q (log n) := by
  have hn' := zero_lt_one.trans hn
  have hp := log_pos hn
  rcases h with h | h
  · refine ⟨_, _, h, by positivity, .inl ⟨(initial_bounds hn hl hlog (by norm_num)).2.1, ?_⟩⟩
    rw [log_rpow hn', mul_div_cancel_right₀ _ hp.ne']
    norm_num
  · refine ⟨_, _, h, by positivity, .inr ⟨(initial_bounds hn hl hlog (by norm_num)).2.1, ?_⟩⟩
    rw [log_rpow hn', mul_div_cancel_right₀ _ hp.ne']
    norm_num

theorem terminal_size (hn : 1 < (n:ℝ)) (hk : 0 < k)
    (hx : 0.125 ≤ Block.level (log n) k) : ⌈(n:ℝ)^(0.125:ℝ)⌉₊ ≤ k := by
  rw [Block.level, le_div_iff₀ (log_pos hn), ← log_rpow (zero_lt_one.trans hn)] at hx
  exact Nat.ceil_le.mpr ((log_le_log_iff (by positivity) (by positivity)).mp hx)

/-- The actual ceiling recursion, constant before the first power d. -/
def sizes (r : Fin 4) (ρ x : ℝ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | i + 1 => if d r ≤ i then
      ⌈(1 + Block.beta r ρ x / ((i:ℝ) + 1)) * (sizes r ρ x k i : ℝ)⌉₊
    else k

theorem sizes_base (r : Fin 4) (ρ x : ℝ) (k : ℕ) : sizes r ρ x k (d r) = k := by
  generalize hn : d r = m
  cases m with
  | zero => rfl
  | succ i => rw [sizes, ite_eq_right (by omega)]

theorem sizes_step (r : Fin 4) (ρ x : ℝ) (k : ℕ) : Block.Powers r ρ x (sizes r ρ x k) := by
  intro i hi _
  rw [sizes, ite_eq_left hi]

theorem powers_exists (r : Fin 4) (ρ x : ℝ) (k : ℕ) :
    ∃ u : ℕ → ℕ, u (d r) = k ∧ Block.Powers r ρ x u :=
  ⟨sizes r ρ x k, sizes_base r ρ x k, sizes_step r ρ x k⟩

def nextSize (r : Fin 4) (ρ x : ℝ) (k : ℕ) := sizes r ρ x k (M r)

theorem advance_size {L ρ : ℝ} (r : Fin 4) (hk : 0 < k) (hx : x = Block.level L k) :
    Block.Advance r L ρ x (Block.level L (nextSize r ρ x k)) :=
  ⟨sizes r ρ x k, by rw [sizes_base]; exact hk, by rw [sizes_base]; exact hx,
    sizes_step r ρ x k, rfl⟩

theorem nextSize_pos {ρ : ℝ} (r : Fin 4) (hk : 0 < k) (hx : 0 < x) (hρ : 0 < ρ) :
    0 < nextSize r ρ x k := by
  have hb : 0 ≤ Block.beta r ρ x :=
    le_min (by positivity) (B_pos r).le
  have hm := BlockRound.block_mono_ceil (d_lt_M r).le hb (sizes_step r ρ x k)
  rw [sizes_base] at hm
  exact hk.trans_le hm

/-- A uniform upper estimate for the last block, independent of the chosen row.
This very coarse estimate suffices to keep the tuple size below n/3. -/
theorem overshoot {L ρ y : ℝ} {r : Fin 4} (hL : 0 < L) (hρ : 0 < ρ)
    (hx : 0 < x) (step : Block.Advance r L ρ x y) : y - x ≤ 262144 / L := by
  have hH : BlockRound.H (d r) (M r) ≤ (M r : ℝ) := by
    unfold BlockRound.H
    calc
      _ ≤ ∑ _i ∈ Finset.Ioc (d r) (M r), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hp : 1 ≤ (i:ℝ) := by
          exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hi).1
        exact div_le_self zero_le_one hp
      _ ≤ (M r : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have hm : (M r : ℝ) ≤ 131072 := by exact_mod_cast M_le r
  have hb : 0 ≤ Block.beta r ρ x := le_min (by positivity) (B_pos r).le
  have hB : B r ≤ 1 := by fin_cases r <;> norm_num [B]
  obtain ⟨v, hv, hstart, hp, hend⟩ := step
  have hu := BlockRound.block_overshoot_ceil (d_lt_M r).le hb
    ((min_le_right _ _).trans hB) hv hp
  rw [hend, hstart, Block.level, Block.level, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [hu, hm, hH]) hL.le

theorem tuple_third (hn : 1 < (n : ℝ)) (hL : 100000000 ≤ log (n:ℝ))
    (hk : 0 < k) (h : Block.level (log n) k ≤ 0.128) : 3 * k ≤ n := by
  rw [Block.level, div_le_iff₀ (log_pos hn)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  rw [← log_le_log_iff (by positivity) (zero_lt_one.trans hn),
    log_mul (by norm_num) (by positivity)]
  linarith only [h, hL, log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]

/-- Feasibility of the test at an actual radius for a given threshold ρ. -/
def Affordable (L x s ρ : ℝ) : Prop :=
  ∃ u e d lam W σ : ℝ, 0.01 ≤ x ∧ Limits x 0.125 u ρ e ∧
    CostRoute.Valid e d lam u W ∧ 0.71865 ≤ σ ∧ σ < 2.011 ∧
    log s / L ≤ σ + 0.00002 ∧ displacement σ (fee ρ) u W < 2.52 ∧
    1.626 + displacement σ (fee ρ) u W + CostOpening.P u < 6.218

/-- A finite sequence of actual integer tuple sizes and radii. Every nonterminal
state has a feasible test. The next radius doubles its multiplier precisely when
the block index changes. -/
inductive Walk (L : ℝ) (k₀ : ℕ) (s₀ : ℝ) : ℕ → ℝ → Prop
  | start : Walk L k₀ s₀ k₀ s₀
  | next {k : ℕ} {x s ρ : ℝ} (past : Walk L k₀ s₀ k s) (hk : 0 < k) (hs : 0 < s)
      (hx : x = Block.level L k) (test : Affordable L x s ρ) :
      Walk L k₀ s₀ (nextSize (index x) ρ x k)
        (scale (index x) (index (Block.level L (nextSize (index x) ρ x k))) * s)

private def Visited (L : ℝ) (k₀ : ℕ) (s₀ x s : ℝ) : Prop :=
  ∃ k, 0 < k ∧ x = Block.level L k ∧ Walk L k₀ s₀ k s

private theorem visited_progress (L : ℝ) (k₀ : ℕ) (s₀ : ℝ) :
    Progress (Visited L k₀ s₀) L := by
  intro x s u ρ e d lam W σ hQ hs hx lim valid lo hi radius disp price
  obtain ⟨k, hk, hlevel, past⟩ := hQ
  have test : Affordable L x s ρ :=
    ⟨u, e, d, lam, W, σ, hx, lim, valid, lo, hi, radius, disp, price⟩
  exact ⟨_, advance_size (ρ := ρ) (index x) hk hlevel,
    _, nextSize_pos (index x) hk (by linarith only [hx]) (by linarith only [lim.rho_low]),
    rfl, .next past hk hs hlevel test⟩

/-- The final overshoot never leaves the range of permissible tuple sizes. -/
theorem Walk.upper {L s₀ s : ℝ} {k₀ : ℕ} (walk : Walk L k₀ s₀ k s)
    (hL : 100000000 ≤ L) (h₀ : Block.level L k₀ ≤ 0.128) :
    Block.level L k ≤ 0.128 := by
  cases walk with
  | start => exact h₀
  | @next k x s ρ _ hk _ hx test =>
    obtain ⟨_, _, _, _, _, _, hx₀, lim, _⟩ := test
    have hL' : 0 < L := by linarith only [hL]
    have hovershoot := overshoot hL' (show 0 < ρ by linarith only [lim.rho_low])
      (show 0 < x by linarith only [hx₀]) (advance_size (index x) hk hx)
    have hδ : 262144 / L ≤ 0.003 := (div_le_iff₀ hL').2 (by linarith only [hL])
    linarith only [hovershoot, hδ, lim.order]

/-- Either opening yields an actual finite sequence satisfying every ceiling
recursion, all routing and price bounds, and both terminal size inequalities.
This is a numerical theorem. Producing the distributions at these sizes is a
separate task. -/
theorem rounded_walk {σ : ℝ} (hn : 1 < (n : ℝ)) (hl : 10^60 ≤ log (n:ℝ))
    (hlog : 10^18 * log (log (n:ℝ)) ≤ log (n:ℝ))
    (which : (x = 0.0158 ∧ σ = 0.71865) ∨ (x = 0.04795 ∧ σ = 1.326)) :
    ∃ k s, Walk (log n) (initial n x) ((n:ℝ)^σ) k s ∧
      ⌈(n:ℝ)^(0.125:ℝ)⌉₊ ≤ k ∧ 3*k ≤ n ∧ 0 < s ∧ s ≤ (n:ℝ)^(2.01102:ℝ) := by
  have hL : 100000000 ≤ log (n:ℝ) := by linarith only [hl]
  have hx : 0.01 ≤ x ∧ x ≤ 0.128 := by rcases which with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  obtain ⟨hk, _, hx'⟩ := initial_bounds hn hl hlog hx.1
  have start : Start (Visited (log n) (initial n x) ((n:ℝ)^σ)) (log n) := by
    apply start_of_floor hn hl hlog
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨_, hk, rfl, .start⟩
    · exact .inr ⟨_, hk, rfl, .start⟩
  obtain ⟨y, s, hy, hs, hu, k, hpos, rfl, walk⟩ := follow _ hL (visited_progress _ _ _) start
  refine ⟨k, s, walk, terminal_size hn hpos hy,
    tuple_third hn hL hpos (walk.upper hL (hx'.trans hx.2)), hs, ?_⟩
  rw [div_le_iff₀ (log_pos hn)] at hu
  rw [← log_le_log_iff hs (by positivity), log_rpow (zero_lt_one.trans hn)]
  linarith only [hu]

end
end Six.CostWalk
end

section
/- Six/Reduction.lean -/
/-! The remaining hypotheses are the opening and the one-block alternative. -/
noncomputable section
open Equiv Real GroupDiameter Babai.Alt Vtlean.NonVN Filter Diameter250
namespace Six.OnAlt
open PowerPrice TraceRegular TraceFinal CostWalk CostBounds

variable {n k : ℕ} {p : Law (A n)} {z : Vector n k}

def Early (z : Vector n k) (u d : ℝ) : Prop :=
  ∃ μ : Law (A n), Test (extend μ) u u ∧ (K μ.mass).PosSemidef ∧
    Energy z μ ≤ ((n:ℝ)^(d+0.0001))^2

def Active (z : Vector n k) (x s : ℝ) : Prop :=
  ∃ (μ : Law (A n)) (t : ℕ), x = Block.level (log n) t ∧
    PastThreshold n t ∧ PositiveDefinite (extend μ) ∧ (K μ.mass).PosSemidef ∧
    Mixes (extend μ) t ∧ Energy z μ ≤ s^2

lemma no_early (b : Barrier p z) {u d : ℝ}
    (price : 1.626 + d + CostOpening.P u < 6.218) : ¬ Early z u d := by
  rintro ⟨μ,h,pd,e⟩
  have c := b.test h pd e
  linarith only [price, c]

lemma no_terminal (hn : Room n) (b : Barrier p z) {x s : ℝ}
    (hx : 0.125 ≤ x) (hs : 0 < s) (hc : log s / log n ≤ 2.011 + 0.00002) :
    ¬ Active z x s := by
  rintro ⟨μ,t,rfl,past,pd,kpd,mix,cost⟩
  rw [Block.level,le_div_iff₀ hn.plus] at hx
  have hit : Test (extend μ) 0.125 0 := by
    refine ⟨pd, by norm_num, by norm_num, le_rfl, t, 1, past, ?_, ?_, ?_⟩
    · linarith only [hx, hn.plus]
    · rw [Nat.cast_one]
      exact one_le_rpow hn.one.le (by norm_num)
    · rwa [pow_one]
  have small : s ≤ (n:ℝ) ^ ((2.011:ℝ) + 0.0001) := by
    rw [← log_le_log_iff hs (rpow_pos_of_pos hn.pos _), log_rpow hn.pos]
    linarith only [(div_le_iff₀ hn.plus).mp hc, hn.plus]
  have co := cost.trans (pow_le_pow_left₀ hs.le small 2)
  have c := b.test (d := 2.011) hit kpd co
  linarith only [CostOpening.final_price, c]

/-- An invariant of the tuple walks and the two ways to leave a single block.
Only the lower level, trace and displacement bounds are needed at the end. -/
structure Dynamics (z : Vector n k) (Q : ℝ → ℝ → Prop) : Prop where
  first : Q (Block.level (log n) (initial n 0.0158)) ((n:ℝ)^(0.71865:ℝ)) ∨
    Q (Block.level (log n) (initial n 0.04795)) ((n:ℝ)^(1.326:ℝ))
  active : ∀ {x s}, Q x s → 0.125 ≤ x → Active z x s
  next : ∀ {x s u r e d lam W σ : ℝ}, Q x s → 0 < s → 0.01 ≤ x →
    Limits x 0.125 u r e → CostRoute.Valid e d lam u W →
    0.71865 ≤ σ → σ < 2.011 → log s / log n ≤ σ + 0.00002 →
    displacement σ (fee r) u W < 2.52 →
    Early z u (displacement σ (fee r) u W) ∨
    ∃ y, Block.Advance (index x) (log n) r x y ∧
      Q y (BlockNext.scale (index x) (index y) * s)

theorem incompatible (hn : Room n) (b : Barrier p z) {Q : ℝ → ℝ → Prop}
    (run : Dynamics z Q) : False := by
  have start := start_of_floor hn.one hn.long hn.logs run.first
  have progress : Progress Q (log n) := by
    intro x s u r e d lam W σ hq hs hx hlim valid hlo hhi price motion cheap
    exact (run.next hq hs hx hlim valid hlo hhi price motion).resolve_left (no_early b cheap)
  obtain ⟨x,s,hx,hs,hc,q⟩ := follow Q (by linarith only [hn.long]) progress start
  exact no_terminal hn b hx hs hc (run.active q hx)

/-- What remains to be constructed from short words. The inputs to the
construction contain no return-time or terminal diameter test. -/
def Construction (n : ℕ) (S : Finset (A n)) : Prop :=
  ∃ p : Law (A n), (K p.mass).PosSemidef ∧
    (∀ g, p.mass g ≠ 0 → g ∈ ball S ((n:ℝ)^(1.626:ℝ))) ∧
    ∀ {k : ℕ}, 0 < k → k ≤ Fintype.card (A n) →
      ∀ z : Vector n k, Energy z p ≤ 1 → (∃ g : A n, (n:ℝ)^(3.59:ℝ) < D z g) →
        ∃ Q, Dynamics z Q

theorem bound_of_construction :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
      Construction n S → diam S ≤ (n:ℝ)^(6.22:ℝ) := by
  filter_upwards [eventually_room, obstruction] with n hn obs
  rintro S gen ⟨w,psd,short,make⟩
  by_contra! bad
  obtain ⟨k,hk,hk',z,b⟩ := obs gen bad w psd short
  obtain ⟨Q,run⟩ := make hk hk' z b.small b.large
  exact incompatible hn b run

/-- Conditional. A common prefactor for the graph and word statements. -/
theorem uniform_of_construction
    (build : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
      diam S ≤ (n:ℝ)^(6.21999:ℝ) ∨ Construction n S) :
    Faster.RealBound (6.22:ℝ) := by
  apply Faster.uniform_real (by norm_num)
  filter_upwards [eventually_room, build, bound_of_construction] with n hn first finish
  intro S gen
  rcases first gen with easy|hard
  · exact easy.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  · exact finish gen hard

end Six.OnAlt
#print axioms Six.OnAlt.uniform_of_construction
end
end

section
/- Six/TraceLazy.lean -/
/-!
# The lazy walk and the displacement of powers

Paper.tex lines 1391–1407 and 3228. We use the interval of 2A+1 successive
powers starting at u^(-A), with repetitions counted. The energy estimate for
the full walk bounds the energy of the opening law and the displacement of
every power individually.
-/

noncomputable section

namespace Six.TraceLazy

open TraceFinal TraceRegular TraceCommon Finset

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A k : ℕ}

/-- Every symmetric lazy probability on a finite group defines a positive walk. -/
theorem positive (p : G → ℝ) (hp : ∑ g, p g = 1) (hpos : ∀ g, 0 ≤ p g)
    (hsym : ∀ g, p g⁻¹ = p g) (hlazy : 1 / 2 ≤ p 1) : (K p).PosSemidef := by
  have ha : (K p).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, K_apply, K_apply]
    simpa using hsym (i * j⁻¹)
  apply ha.posSemidef_iff_eigenvalues_nonneg.mpr
  intro l
  change 0 ≤ ha.eigenvalues l
  have hx := ha.eigenvalues_mem_spectrum_real l
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hx
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hx
  have hn (j : G) : 0 ≤ K p i j := hpos (i * j⁻¹)
  simp only [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs,
    fun j => abs_of_nonneg (hn j), Finset.sum_erase_eq_sub (Finset.mem_univ i),
    row_sum p i, hp, K_apply p i i, mul_inv_cancel] at hi
  linarith only [(abs_le.mp hi).1, hlazy]

def power (u : G) (A i : ℕ) := u ^ i * (u ^ A)⁻¹

def powers (u : G) (A : ℕ) (g : G) : ℝ :=
  (∑ i ∈ range (2*A+1), if power u A i = g then (1 : ℝ) else 0) / (2*A+1 : ℝ)

def law (v : G → ℝ) (u : G) (A : ℕ) (g : G) : ℝ :=
  (if g = 1 then 1 / 2 else 0) + (v g + v g⁻¹) / 8 + powers u A g / 4

omit [Fintype G] in
theorem powers_nonneg (u : G) (A : ℕ) (g : G) : 0 ≤ powers u A g := by
  unfold powers
  positivity

theorem powers_mean (u : G) (A : ℕ) (f : G → ℝ) :
    ∑ g, powers u A g * f g =
      (∑ i ∈ range (2*A+1), f (power u A i)) / (2*A+1 : ℝ) := by
  simp only [powers, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp

theorem powers_mass (u : G) (A : ℕ) : ∑ g, powers u A g = 1 := by
  have h := powers_mean u A fun _ => 1
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] at h
  rw [h, div_self (by positivity)]

omit [Fintype G] [DecidableEq G] in
theorem power_rev (u : G) (A i : ℕ) (hi : i ≤ 2*A) :
    power u A (2*A-i) = (power u A i)⁻¹ := by
  unfold power
  rw [mul_inv_rev, inv_inv]
  apply mul_right_cancel (b := u^A)
  rw [inv_mul_cancel_right]
  apply mul_right_cancel (b := u^i)
  rw [← pow_add, Nat.sub_add_cancel hi, two_mul, pow_add]
  rw [mul_assoc, pow_mul_comm u A i, mul_assoc, inv_mul_cancel_left]

omit [Fintype G] in
theorem powers_inv (u : G) (A : ℕ) (g : G) : powers u A g⁻¹ = powers u A g := by
  unfold powers
  congr 1
  rw [← sum_range_reflect (fun i => if power u A i = g⁻¹ then (1 : ℝ) else 0)]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel, power_rev _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi))]
  simp

theorem law_mass (v : G → ℝ) (hv : ∑ g, v g = 1) (u : G) (A : ℕ) :
    ∑ g, law v u A g = 1 := by
  have h : (∑ g, v g⁻¹) = ∑ g, v g := Equiv.sum_comp (Equiv.inv G) v
  simp only [law, sum_add_distrib, ← sum_div, h, hv, powers_mass]
  simp
  norm_num

omit [Fintype G] in
theorem law_nonneg (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) (u : G) (A : ℕ) (g : G) :
    0 ≤ law v u A g := by
  unfold law
  have := powers_nonneg u A g
  have h := hv g
  have hi := hv g⁻¹
  positivity

theorem law_positive (v : G → ℝ) (hv : ∑ g, v g = 1) (hpos : ∀ g, 0 ≤ v g)
    (u : G) (A : ℕ) : (K (law v u A)).PosSemidef := by
  apply positive _ (law_mass v hv u A) (law_nonneg v hpos u A)
  · intro g
    simp [law, powers_inv, add_comm (v g⁻¹)]
  · simp only [law, ite_true, inv_one]
    linarith only [hpos 1, powers_nonneg u A 1]

theorem component_energy (v : G → ℝ) (hpos : ∀ g, 0 ≤ v g) (u : G) (A : ℕ)
    (z : Fin k → EuclideanSpace ℝ G) (hz : energy ρ (law v u A) z ≤ 1) :
    energy ρ v z ≤ 4 ∧ energy ρ (powers u A) z ≤ 4 := by
  simp only [energy_eq] at hz ⊢
  have h : (∑ g, v g⁻¹ * D z g ^ 2) = ∑ g, v g * D z g ^ 2 := by
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    simp [D_inv]
  have hb : 0 ≤ ∑ g, (if g = (1 : G) then (1 : ℝ) / 2 else 0) * D z g ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have hv : 0 ≤ ∑ g, v g * D z g ^ 2 :=
    sum_nonneg fun g _ => mul_nonneg (hpos g) (sq_nonneg _)
  have hp : 0 ≤ ∑ g, powers u A g * D z g ^ 2 :=
    sum_nonneg fun g _ => mul_nonneg (powers_nonneg u A g) (sq_nonneg _)
  simp only [law, add_mul, div_mul_eq_mul_div, sum_add_distrib, ← sum_div, h] at hz
  constructor <;> linarith only [hz, hb, hv, hp]

/-- The overlap of two translates of the interval of powers has size at
least A+1. Repeated values of the powers cause no problem. -/
theorem small_power (u : G) (z : Fin k → EuclideanSpace ℝ G)
    (hz : energy ρ (powers u A) z ≤ 4) (j : ℕ) (hj : j ≤ A) :
    D z (u ^ j) ≤ 6 := by
  rw [energy_eq, powers_mean, div_le_iff₀ (by positivity)] at hz
  let f (i : ℕ) := D z (power u A i) ^ 2
  have hb (t : ℕ) (ht : t ≤ A) :
      (∑ i ∈ range (A+1), f (t+i)) ≤ 4 * (2*A+1 : ℝ) := by
    apply le_trans _ hz
    exact sum_le_sum_of_injOn (fun i => t+i)
      (fun _ _ _ _ h => Nat.add_left_cancel h)
      (by
        intro i hi
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (by have := mem_range.mp ha; omega))
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have h (i : ℕ) : D z (u ^ j) ^ 2 ≤ 2 * f (j+i) + 2 * f (0+i) := by
    have hc := D_mul z (power u A (j+i)) (power u A i)⁻¹
    have he : power u A (j+i) * (power u A i)⁻¹ = u ^ j := by
      unfold power
      rw [pow_add, mul_assoc (u ^ j) (u ^ i), mul_inv_cancel_right]
    rw [he, D_inv] at hc
    have hsq := pow_le_pow_left₀ (show 0 ≤ D z (u ^ j) from norm_nonneg _) hc 2
    rw [zero_add]
    unfold f
    linarith only [hsq, sq_nonneg (D z (power u A (j+i)) - D z (power u A i))]
  have hh := Finset.sum_le_sum (s := range (A+1)) fun i _ => h i
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, sum_add_distrib,
    ← mul_sum, ← mul_sum] at hh
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < A+1)
  linarith only [hh, hb j hj, hb 0 (Nat.zero_le _), Nat.cast_nonneg (α := ℝ) A]

theorem all_powers (u : G) (z : Fin k → EuclideanSpace ℝ G)
    (hz : energy ρ (powers u A) z ≤ 4) (hA : 0 < A) (j : ℕ) :
    D z (u ^ j) ≤ 6 * (1 + (j : ℝ) / A) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j ≤ A
    · exact (small_power u z hz _ hj).trans (by
        have h : 0 ≤ (j : ℝ) / A := by positivity
        linarith only [h])
    have hi := ih (j - A) (by omega)
    have h := D_mul z (u ^ (j-A)) (u ^ A)
    rw [← pow_add, Nat.sub_add_cancel (by omega)] at h
    rw [Nat.cast_sub (by omega), sub_div, div_self (by positivity)] at hi
    linarith only [hi, h, small_power u z hz A le_rfl]

omit [DecidableEq G] [Fintype G] in
theorem power_length (L : G → ℝ) (hL : ∀ x, 0 ≤ L x) (h1 : L 1 = 0)
    (hm : ∀ x y, L (x * y) ≤ L x + L y) (hi : ∀ x, L x⁻¹ = L x)
    (u : G) (i : ℕ) (hli : i < 2*A+1) :
    L (power u A i) ≤ (A : ℝ) * L u := by
  have hpow (m : ℕ) : L (u ^ m) ≤ (m : ℝ) * L u := by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (hm _ _).trans (add_le_add_left ih _)
  rcases le_total A i with h | h
  · have he : power u A i = u ^ (i - A) := by
      unfold power
      apply mul_right_cancel (b := u ^ A)
      rw [inv_mul_cancel_right, ← pow_add, Nat.sub_add_cancel h]
    rw [he]
    exact (hpow _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (hL u))
  · have he : power u A i = (u ^ (A - i))⁻¹ := by
      apply inv_injective
      apply mul_right_cancel (b := u ^ i)
      rw [power, mul_inv_rev, inv_inv, inv_inv, inv_mul_cancel_right,
        ← pow_add, Nat.sub_add_cancel h]
    rw [he, hi]
    exact (hpow _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (hL u))

omit [Fintype G] in
theorem law_radius (L : G → ℝ) (hL : ∀ x, 0 ≤ L x) (h1 : L 1 = 0)
    (hm : ∀ x y, L (x * y) ≤ L x + L y) (hi : ∀ x, L x⁻¹ = L x)
    (u : G) (v : G → ℝ) {R : ℝ} (hv : ∀ g, v g ≠ 0 → L g ≤ R)
    (hu : (A : ℝ) * L u ≤ R) (g : G) (hg : law v u A g ≠ 0) : L g ≤ R := by
  by_contra! bad
  have hn : g ≠ 1 := by
    rintro rfl
    exact bad.not_ge (h1.le.trans ((mul_nonneg (Nat.cast_nonneg _) (hL _)).trans hu))
  have hv₁ : v g = 0 := by_contra fun hn' => bad.not_ge (hv _ hn')
  have hv₂ : v g⁻¹ = 0 := by_contra fun hn' => bad.not_ge ((hi g).ge.trans (hv _ hn'))
  have hp : powers u A g = 0 := by
    unfold powers
    rw [sum_eq_zero, zero_div]
    intro i h
    have hne : power u A i ≠ g := by
      intro he
      apply bad.not_ge
      rw [← he]
      exact (power_length L hL h1 hm hi u i (mem_range.mp h)).trans hu
    simp [hne]
  simp [law, hn, hv₁, hv₂, hp] at hg

/-- The hypotheses on the opening walk are stated just in terms of ordinary
length. The constructed walk and the common vector need no extra assumptions. -/
theorem eventually_opening : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G],
    (Fintype.card G : ℝ) ≤ (n : ℝ) ^ n →
    ∀ (L : G → ℝ), (∀ g, 0 ≤ L g) → L 1 = 0 →
    (∀ g h, L (g * h) ≤ L g + L h) → (∀ g, L g⁻¹ = L g) →
    (∃ g, (n : ℝ) ^ (6.22 : ℝ) < L g) →
    ∀ (v : G → ℝ) (u : G) (A : ℕ), (∑ g, v g) = 1 → (∀ g, 0 ≤ v g) →
    (∀ g, v g ≠ 0 → L g ≤ (n : ℝ) ^ (1.626 : ℝ)) →
    0 < A → (A : ℝ) * L u ≤ (n : ℝ) ^ (1.626 : ℝ) →
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card G ∧ ∃ z : Fin k → EuclideanSpace ℝ G,
      energy ρ v z ≤ 4 ∧ (∀ j : ℕ, D z (u ^ j) ≤ 6 * (1 + (j : ℝ) / A)) ∧
      (∃ g : G, (n : ℝ) ^ (3.59 : ℝ) < D z g) ∧
      ∀ (q : G → ℝ) (M : ℕ) (s : ℝ), (∑ g, q g) = 1 → (K q).PosSemidef →
        (n : ℝ) * Real.log n ≤ M → (Fintype.card G : ℝ) * (K q ^ M) 1 1 ≤ 3 / 2 →
        energy ρ q z ≤ s ^ 2 → (n : ℝ) ^ (8.187 : ℝ) ≤ 6 * s ^ 2 * M := by
  filter_upwards [eventually_test] with n test
  intro G _ _ _ hcard L hL h1 hm hi hfar v u A hv hpos hlen hA hu
  let d (i j : G) := L (i * j⁻¹)
  have hd (i : G) : d i i = 0 := by simp [d, h1]
  have ht (i j l : G) : d i l ≤ d i j + d j l := by
    simpa [d, mul_assoc] using hm (i * j⁻¹) (j * l⁻¹)
  obtain ⟨g, hg⟩ := hfar
  obtain ⟨k, hk, hk', z, hz, hmove, htest⟩ := test hcard (law v u A) (law_mass v hv u A)
    (law_positive v hv hpos u A) (law_nonneg v hpos u A) d hd ht
    (fun i j => law_radius L hL h1 hm hi u v hlen hu (i * j⁻¹)) ⟨g, 1, by simpa [d] using hg⟩
  have hc := component_energy v hpos u A z hz
  exact ⟨k, hk, hk', z, hc.1, all_powers u z hc.2 hA, hmove, htest⟩

end Six.TraceLazy
end
end

section
/- Six/LazyOpening.lean -/
/-! The walk in Sections 15 and 17 on the original Cayley graph. -/
noncomputable section
open Real Equiv GroupDiameter Babai.Alt Vtlean.NonVN Vtlean.FiniteSimple Diameter250
namespace Six.OnAlt
open TraceRegular TraceFinal
variable {n : ℕ} {S : Finset (A n)}

def length (S : Finset (A n)) (g : A n) : ℝ :=
  (SimpleGraph.mulCayley (S : Set (A n))).dist 1 g

lemma length_nonneg (S : Finset (A n)) (g : A n) : 0 ≤ length S g := Nat.cast_nonneg _
lemma length_unit (S : Finset (A n)) : length S 1 = 0 := by simp [length]

lemma length_iff (gen : Subgroup.closure (S : Set (A n)) = ⊤) {g : A n} {a : ℝ}
    (ha : 0 ≤ a) : length S g ≤ a ↔ g ∈ ball S a := by
  cases subsingleton_or_nontrivial (A n) with
  | inl trivialG =>
    rw [Subsingleton.elim g 1, length_unit]
    simp [ha]
  | inr nt =>
    simpa only [length, inv_one, one_mul] using dist_iff gen 1 g ha

lemma length_here (gen : Subgroup.closure (S : Set (A n)) = ⊤) (g : A n) :
    g ∈ ball S (length S g) := (length_iff gen (length_nonneg _ _)).mp le_rfl

lemma length_sub (gen : Subgroup.closure (S : Set (A n)) = ⊤) (g h : A n) :
    length S (g*h) ≤ length S g + length S h :=
  (length_iff gen (add_nonneg (length_nonneg _ _) (length_nonneg _ _))).mpr
    (mem_ball_mul (length_nonneg _ _) (length_nonneg _ _) (length_here gen g) (length_here gen h))

lemma length_inv (gen : Subgroup.closure (S : Set (A n)) = ⊤) (g : A n) :
    length S g⁻¹ = length S g := by
  have le (u : A n) : length S u⁻¹ ≤ length S u :=
    (length_iff gen (length_nonneg _ _)).mpr (mem_ball_inv (length_here gen u))
  exact le_antisymm (le g) (by simpa using le g⁻¹)

def cutoff (n : ℕ) := ⌊(n:ℝ)^(0.56:ℝ)⌋₊

theorem cutoff_pos (hn : Room n) : 0 < cutoff n :=
  Nat.floor_pos.mpr (one_le_rpow hn.one.le (by norm_num))

lemma power_word (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    {u : A n} (hu : u ∈ ball S ((n:ℝ)^(1.066:ℝ))) :
    (cutoff n:ℝ) * length S u ≤ (n:ℝ)^(1.626:ℝ) := by
  have c := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg n) (0.56:ℝ))
  have l := (length_iff gen (by positivity)).mpr hu
  exact (mul_le_mul c l (length_nonneg _ _) (by positivity)).trans
    (by rw [← rpow_add hn.pos]; norm_num)

/-- Build the first positive walk. The output for z is a simultaneous
bound on the two components, with no independence assumption. -/
theorem lazy_construction (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (V : Law (A n)) {u : A n} (hu : u ∈ ball S ((n:ℝ)^(1.066:ℝ)))
    (hv : ∀ g, V.mass g ≠ 0 → g ∈ ball S ((n:ℝ)^(1.626:ℝ)))
    (run : ∀ {k}, 0 < k → k ≤ Fintype.card (A n) →
      ∀ z : Vector n k, Energy z V ≤ 4 →
      (∀ j : ℕ, D z (u ^ j) ≤ 6 * (1 + (j:ℝ) / cutoff n)) →
      (∃ g, (n:ℝ)^(3.59:ℝ) < D z g) → ∃ Q, Dynamics z Q) : Construction n S := by
  let p := TraceLazy.law V.mass u (cutoff n)
  let μ := Law.ofMass p (TraceLazy.law_nonneg _ V.mass_nonneg _ _)
    (TraceLazy.law_mass _ V.sum_mass _ _)
  have eq : μ.mass = p := funext fun g => Law.mass_ofMass _ _ _ _
  refine ⟨μ, ?_, ?_, ?_⟩
  · rw [eq]
    exact TraceLazy.law_positive _ V.sum_mass V.mass_nonneg _ _
  · intro g hg
    rw [eq] at hg
    rw [← length_iff gen (by positivity)]
    exact TraceLazy.law_radius _ (length_nonneg S) (length_unit S)
      (length_sub gen) (length_inv gen) _ V.mass
      (fun v h => (length_iff gen (by positivity)).mpr (hv v h))
      (power_word hn gen hu) _ hg
  · intro k hk hkn z hz big
    rw [Energy, eq] at hz
    obtain ⟨v,b⟩ := TraceLazy.component_energy _ V.mass_nonneg u (cutoff n) z hz
    exact run hk hkn z v (TraceLazy.all_powers u z b (cutoff_pos hn)) big

end Six.OnAlt
#print axioms Six.OnAlt.lazy_construction
end
end

section
/- Faster/ShortRamp.lean -/
/-!
# The price of advancing from the intermediate law

Refine the number of doublings in Improved.BridgeBand. For the final
conversion we only need to reach each prescribed tuple. Both the extra
squarings and the information cost are bounded by powers of log n.
-/
noncomputable section
open Real Finset Equiv Vtlean.NonVN GroupDiameter Babai.Alt
namespace Diameter250.Shuffle
variable {n t k m : ℕ} {S : Finset (A n)} {r b c : ℝ} {μ : Law (Perm (Fin n))}

lemma ramp_repeats (hn : Room n) {v : ℕ} (lo : 1 ≤ v) (cap : (v:ℝ) ≤ log (n:ℝ)^5) :
    ∃ k : ℕ, (2:ℝ)^k ≤ (n:ℝ)^(1/10000:ℝ) ∧
      (1/2:ℝ)^(2^k:ℕ) ≤ ((n:ℝ)^(22*v))⁻¹ := by
  have np := hn.pos
  have lp := hn.plus
  have vp : (1:ℝ) ≤ v := Nat.one_le_cast.mpr lo
  have floor : 1 ≤ 44*(v:ℝ)*log (n:ℝ) := by
    linarith only [hn.L,mul_le_mul_of_nonneg_right vp lp.le]
  obtain ⟨i,l,u⟩ := exists_nat_pow_near floor (by norm_num : (1:ℝ)<2)
  refine ⟨i+1,?_,?_⟩
  · apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
    rw [pow_succ]
    have c : 88 ≤ log (n:ℝ)^4 :=
      (by linarith only [hn.L] : 88 ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.L]) (by decide))
    linarith only [mul_le_mul_of_nonneg_right cap lp.le,l,
      mul_le_mul_of_nonneg_right c (show 0 ≤ log (n:ℝ)^6 by positivity)]
  rw [one_div,inv_pow,inv_le_inv₀ (by positivity) (by positivity),
    ← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [u,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show (0:ℝ) ≤ 2^(i+1) by positivity), pow_pos (by norm_num : (0:ℝ)<2) (i+1)]

lemma ramp_entropy (hn : Room n) (top : (t:ℝ) ≤ log (n:ℝ)^5) :
    ↑(2*t:ℕ)*log (n:ℝ) ≤ (n:ℝ)^(1/10000:ℝ) := by
  have l := hn.plus
  have a : 2 ≤ log (n:ℝ)^4 := (by linarith only [hn.L] : 2 ≤ log (n:ℝ)).trans
    (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  push_cast
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ log (n:ℝ)^6 by positivity),
    mul_le_mul_of_nonneg_right top l.le]

theorem ramp_cross (hn : Room n) (hr : 0 ≤ r)
    (hl : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    (ht : 2*t ≤ n) (lo : 2 ≤ t) (top : (t:ℝ) ≤ log (n:ℝ)^5)
    (quality : collisions t (symmetrize μ ^ m) ≤ 1+1/2)
    (bill : (n:ℝ)^(1/10000:ℝ)*m ≤ (n:ℝ)^b)
    (ab : 1/10000 ≤ b) (price : (1/10000+b)/2+1/10000 ≤ c) :
    Babai.Reaches (ball S ((n:ℝ)^c*r)) (Tuples n t) := by
  obtain ⟨k,cost,s⟩ := ramp_repeats hn (by omega) top
  have a := (repeat_power ht quality k).trans s
  rw [←pow_mul] at a
  have bnd : ((m * 2^k:ℕ):ℝ) ≤ (n:ℝ)^b := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    exact (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)).trans bill
  intro x g
  exact Walk.reach_quick hn hr hl (probability hn (by omega) (by omega) a x (g • x))
    bnd (ramp_entropy hn top) ab price

lemma narrow_ramp (d : Band n t) :
    log (distance n t) < log (distance n (ramp n)) + 122/1000 := by
  have hn := d.tall
  have gl : log (n:ℝ)^(1886/1000:ℝ) ≤ ramp n := Nat.le_ceil _
  have a := log_le_log (rpow_pos_of_pos hn.plus _) gl
  have b := log_le_log d.roomy.pos
    (show (t:ℝ) ≤ (1000*log (n:ℝ))^2 from (Nat.lt_ceil.mp d.below).le)
  rw [log_rpow hn.plus] at a
  rw [log_pow,log_mul (by norm_num) hn.plus.ne'] at b
  push_cast at b
  have gp : 0 < distance n (ramp n) := by
    unfold distance
    linarith only [a,hn.deep]
  rw [log_lt_iff_lt_exp (zero_lt_one.trans_le d.room),exp_add,exp_log gp]
  have c : 1129/1000 ≤ exp (122/1000) := by
    have q : (1 + 122/1000/64:ℝ)^64 ≤ (exp (122/1000/64))^64 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (122/1000/64)]) _
    rw [← Real.exp_nat_mul, show (↑(64:ℕ):ℝ)*(122/1000/64)=122/1000 by norm_num] at q
    exact le_trans (by norm_num) q
  have room : distance n t < distance n (ramp n) * (1129/1000) := by
    unfold distance
    linarith only [a,b,hn.deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]
  exact room.trans_le (mul_le_mul_of_nonneg_left c gp.le)

lemma short_ramp_price (hn : Room n) :
    (n:ℝ)^(1/10000:ℝ) * 2^⌈514/1000*log (n:ℝ)⌉₊ ≤ (n:ℝ)^(357/1000:ℝ) := by
  have np := hn.pos
  have lp := hn.plus
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 514/1000 * log (n:ℝ))
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow np,log_pow,log_rpow np]
  linarith only [hn.L,h,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg ⌈514/1000*log (n:ℝ)⌉₊)]

theorem short_ramp (hn : Tall n) (hr : 0 ≤ r) (h : Level S r (ramp n)) :
    Babai.Reaches (ball S ((n:ℝ)^(179/1000:ℝ)*r)) (Tuples n (start n)) := by
  have pn := hn.size
  have z := hn.start_low
  by_cases top : start n ≤ ramp n
  · intro x g
    exact ((h.restrict top).radius (le_mul_of_one_le_left hr
      (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 179/1000)))).transport (by omega) x (g • x)
  let k := ⌈514/1000*log (n:ℝ)⌉₊
  obtain ⟨ht,μ,hμ⟩ := h
  have hm := liftLaw_mixes (t:=ramp n) (by omega) (precision_lt
    (by have := ramp_large hn.toRoom;omega) (by omega)).le hμ
  rcases ramp_steps hn (Walk.mix_symm hm) (lt_of_not_ge top) k with ok|⟨t,d,hg,-⟩
  · apply ramp_cross hn.toRoom hr (fun _ hg => liftLaw_support μ hg)
      (by have := hn.toLarge.spare;omega) (by omega) hn.start_le ok
      (b:=357/1000) _ (by norm_num) (by norm_num)
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact short_ramp_price hn.toRoom
  have p := hn.plus
  have lo : 122/1000 ≤ (k:ℝ)/(421/100*log (n:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    unfold k
    linarith only [Nat.le_ceil (514/1000*log (n:ℝ)),p]
  exact False.elim (by linarith only [narrow_ramp d,hg,lo])

end Diameter250.Shuffle
end
end

section
/- Improved/FinalJump.lean -/
/-!
# The last volume step in the initialization

The usual volume argument lets us pass from 10000 L/log L entries
to the intermediate range, then the adaptive shuffle applies.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Later
variable {n t k j : ℕ} {r R : ℝ} {S : Finset (A n)}

def Rich (S : Finset (A n)) (R : ℝ) : Prop :=
  log (n:ℝ)^(29/10:ℝ) ≤ volume S R

lemma Rich.small (hn : Room n) (h : Rich S R) : log (n:ℝ)^(257/100:ℝ) ≤ volume S R :=
  (rpow_le_rpow_of_exponent_le (by linarith only [hn.L]) (by norm_num : (257:ℝ)/100 ≤ 29/10)).trans h

lemma Rich.permits (hn : Tall n) (h : Rich S R) :
    (Later.permits n:ℝ)*log (n:ℝ) < volume S R := by
  have l := hn.plus
  have e : 2 < log (n:ℝ)^(7/1000:ℝ) := by
    rw [←log_lt_log_iff (by norm_num) (by positivity),log_rpow l]
    linarith only [hn.deep,Real.log_two_lt_d9]
  apply lt_of_lt_of_le _ h
  apply (mul_le_mul_of_nonneg_right (permits_hi hn) l.le).trans_lt
  apply (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right e
    (rpow_pos_of_pos l (1893/1000))) l).trans_le
  rw [←rpow_add l,←rpow_add_one l.ne',show (7:ℝ)/1000+1893/1000+1 = 29/10 by norm_num]

lemma permits_small (hn : Tall n) : permits n ≤ start n := by
  refine Nat.ceil_le.mpr (le_trans ?_ (start_sq n))
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by linarith only [hn.L]) (by norm_num)

lemma reduction_ratio (hn : Tall n) :
    ((Shuffle.ramp n:ℝ)/permits n)^(stop n-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have p := hn.pos
  have l := hn.plus
  have a : 0 < (Shuffle.ramp n:ℝ) := Nat.cast_pos.mpr
    (by have := Shuffle.ramp_large hn.toRoom;omega)
  have cap : log (n:ℝ)^(1893/1000:ℝ) ≤ permits n := Nat.le_ceil _
  have b : 0 < (permits n:ℝ) := lt_of_lt_of_le (by positivity) cap
  have d := log_le_log (by positivity) cap
  rw [log_rpow l,← ht hn] at d
  have u : (10000:ℝ)*log (n:ℝ) ≤ (stop n-1:ℕ)*height n := by
    rw [stop,Nat.add_sub_cancel]
    exact (div_le_iff₀ (zero_lt_one.trans_le (height_one n))).mp (Nat.le_ceil _)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,log_inv,log_pow,
    log_div a.ne' b.ne',Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (stop n-1)),
    mul_le_mul_of_nonneg_left (ramp_log hn) (Nat.cast_nonneg (α:=ℝ) (stop n-1)),u,l]

lemma permits_low (hn : Tall n) : (permits n:ℝ) ≤ log (n:ℝ)^2 := by
  apply (permits_hi hn).trans
  have l := hn.plus
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_rpow l,log_pow]
  push_cast
  linarith only [hn.deep,log_two_lt_d9]

lemma stop_price (hn : Tall n) :
    log (n:ℝ)^15 * Cheap.boost n (stop n) ≤ (n:ℝ)^(1/100:ℝ) := by
  have l := hn.plus
  have p := hn.pos
  have t : 15000 ≤ (stop n:ℝ) := by exact_mod_cast (root_big hn).trans (root_stop hn)
  have u : 100*log (n:ℝ)/stop n ≤ log (n:ℝ)/150 := by
    rw [div_le_iff₀ (by linarith only [t] : 0 < (stop n:ℝ))]
    linarith only [mul_le_mul_of_nonneg_right t l.le]
  unfold Cheap.boost
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp,log_rpow p]
  push_cast
  linarith only [hn.logs,u,l]

lemma finish (hn : Tall n) (quick : EndCost n (9/10000) 8) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (v : Rich S r) (lev : Level S r (stop n)) :
    Outcome S ((n:ℝ)^(24/100:ℝ)*r) := by
  have l := root_big hn
  have u := root_stop hn
  have a := ramp_le hn
  have b := permits_small hn
  have c := hn.toLarge.spare
  have p := hn.pos
  have q := zero_lt_one.trans_le hr
  have big := stop_ramp hn
  have t0 : 0 < (Shuffle.ramp n:ℝ) := Nat.cast_pos.mpr (by omega)
  have small : 4*Shuffle.ramp n ≤ n := by
    have hi : (Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^4 :=
      (Nat.cast_le.mpr a).trans ((permits_low hn).trans
        (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide)))
    have y : 4*(Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ)=6+4 by decide,pow_add]
      exact mul_le_mul ((by linarith only [hn.L] : 4 ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.L]) (by decide))) hi t0.le (by positivity)
    have e := hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 1))
    rw [rpow_one] at e
    exact_mod_cast y.trans e
  rcases Local.cheap_volume (u:=permits n) hn.toLarge gen hr lev (by omega) big
      (by omega) a (by omega) (v.permits hn) (reduction_ratio hn) with done|arrived
  · have p2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.size;omega)
    exact (pay_early (mul_le_mul_of_nonneg_right p2 q.le) done).radius
      (le_mul_of_one_le_left q.le (one_le_rpow hn.one.le (by norm_num)))
  have reach : Babai.Reaches (ball S ((n:ℝ)^(1/100:ℝ)*r)) (Tuples n (Shuffle.ramp n)) := by
    apply arrived.mono
    apply ball_mono
    have e : (Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^2 :=
      (Nat.cast_le.mpr a).trans (permits_low hn)
    have price : 48*(Shuffle.ramp n:ℝ)^2 ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ) = 6 + 2*2 by decide,pow_add,pow_mul]
      exact mul_le_mul (le_trans (by linarith only [hn.L] : 48 ≤ log (n:ℝ))
        (le_self_pow₀ (by linarith only [hn.L]) (by decide)))
        (pow_le_pow_left₀ t0.le e _) (by positivity) (by positivity)
    have bound := price.trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 1/100)))
    linarith only [mul_le_mul_of_nonneg_right bound q.le]
  have up := le_mul_of_one_le_left q.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 1/100))
  rcases renew hn.toRoom quick gen (by omega) (hr.trans up) (lev.radius up)
      big (a.trans b) reach with done|law
  · apply done.radius
    rw [← mul_assoc,←rpow_add p]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le
  have u' := law.radius (mul_le_mul_of_nonneg_right (stop_price hn) (q.le.trans up))
  let R := (n:ℝ)^(21/100:ℝ)*((n:ℝ)^(1/100:ℝ)*((n:ℝ)^(1/100:ℝ)*r))
  have z : 0 < R := by unfold R; positivity
  have top := hn.start_low
  have reach' : Babai.Reaches (ball S (12*(start n:ℝ)^2*(2*R+2*R)))
      (Tuples n (start n)) := by
    apply (Shuffle.ramp_to_transport hn (by positivity) u').mono
    apply ball_mono
    change R ≤ _
    nlinarith only [z, mul_le_mul_of_nonneg_right (one_le_pow₀
      (Nat.one_le_cast.mpr (by omega : 1 ≤ start n)) (n:=2)) z.le]
  have base : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_rpow hn.one.le (by norm_num))
    (one_le_mul_of_one_le_of_one_le (one_le_rpow hn.one.le (by norm_num)) (hr.trans up))
  apply (recover hn.toRoom quick gen base reach').radius
  unfold R
  rw [←mul_assoc,←mul_assoc,←mul_assoc,←rpow_add p,←rpow_add p,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le

end Diameter250.Later
end
end

section
/- Improved/Tally.lean -/
/-!
# The cumulative price of renewing the tuple law
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {a b j : ℕ}
open Babai.Alt.Boot

lemma width_big (hn : Tall n) : 2000 ≤ width n := by
  unfold width
  have := root_big hn
  omega

lemma width_top (hn : Tall n) : width n ≤ stop n :=
  (Nat.div_le_self _ _).trans (root_stop hn)

lemma width_bound (hn : Tall n) : √(log (n:ℝ)) ≤ 5*(width n:ℝ) := by
  have a : root n ≤ 5*width n := by
    unfold width
    have := root_big hn
    omega
  exact (Nat.le_ceil _).trans (by exact_mod_cast a)

lemma width_charge (hn : Tall n) :
    10^10*height n*(width n:ℝ) ≤ log (n:ℝ) := by
  have u := mul_le_mul_of_nonneg_right (hs hn) (sqrt_nonneg (log (n:ℝ)))
  rw [←sq,sq_sqrt hn.plus.le] at u
  have v := (Nat.cast_le (α:=ℝ) |>.mpr (show width n ≤ root n from Nat.div_le_self _ _)).trans
    (root_hi hn)
  linarith only [u,mul_le_mul_of_nonneg_left v (zero_le_one.trans (height_one n)),hn.plus]

lemma refresh (hn : Tall n) (base : width n ≤ k) :
    log (log (n:ℝ)^15 * Cheap.boost n k) ≤ 1/10^8 * height n * width n := by
  have l := hn.plus
  have m : 10^12 ≤ (width n:ℝ) := by
    linarith only [width_bound hn,hs hn,lowerH hn]
  have b : (width n:ℝ) ≤ k := Nat.cast_le.mpr base
  have x : 0 < (width n:ℝ) := by linarith only [m]
  have a := pow_le_pow_left₀ (Real.sqrt_nonneg _) (width_bound hn) 2
  rw [Real.sq_sqrt l.le] at a
  have z : 100*log (n:ℝ)/k ≤ 2500*(width n:ℝ) := by
    rw [div_le_iff₀ (x.trans_le b)]
    linarith only [a,mul_le_mul_of_nonneg_left b x.le]
  rw [Cheap.boost, log_mul (by positivity) (exp_pos _).ne',log_exp,log_pow,←ht hn]
  push_cast
  linarith only [z,mul_le_mul_of_nonneg_right (lowerH hn) x.le,
    mul_le_mul_of_nonneg_left m (zero_le_one.trans (height_one n)),x]

def bill (n k : ℕ) :=
  24/100*log (n:ℝ) + 11/10^8*height n*((stop n:ℝ)-k+width n)

lemma floor_bill (top : k ≤ stop n) :
    24/100*log (n:ℝ) ≤ bill n k := by
  have p := zero_lt_one.trans_le (height_one n)
  have y : 0 ≤ (stop n:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr top)
  unfold bill
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg y (by positivity)))

lemma start_bill (hn : Tall n) : bill n (width n) ≤ 26/100*log (n:ℝ) := by
  have hp := zero_lt_one.trans_le (height_one n)
  have l := hn.plus
  have h : (stop n:ℝ)*height n ≤ (10000:ℝ)*log (n:ℝ)+2*height n := by
    have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ (10000:ℝ)*log (n:ℝ)/height n)
    rw [stop,Nat.cast_add,Nat.cast_one]
    have q := mul_le_mul_of_nonneg_right x.le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at q
    linarith only [q]
  have y := hn.logs
  rw [←ht hn] at y
  unfold bill
  linarith only [h,y,l]

lemma charge (hn : Tall n) (base : width n ≤ k) :
    exp (bill n (k+width n)) * (log (n:ℝ)^15 * Cheap.boost n k) * step n^width n ≤
      exp (bill n k) := by
  have p := hn.plus
  have a := zero_lt_one.trans_le (step_size hn).1
  have z : 0 < Cheap.boost n k := exp_pos _
  rw [←log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
      log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp,log_pow]
  unfold bill
  rw [Nat.cast_add]
  linarith only [refresh hn base, mul_le_mul_of_nonneg_left (step_size hn).2
    (Nat.cast_nonneg (α:=ℝ) (width n))]

lemma charge_last (hn : Tall n) (top : k ≤ stop n) :
    (n:ℝ)^(1/10:ℝ) * step n^width n ≤ exp (bill n k) := by
  have p := hn.pos
  have a := zero_lt_one.trans_le (step_size hn).1
  rw [←log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_rpow p,log_pow]
  unfold bill
  have z := zero_le_one.trans (height_one n)
  linarith only [hn.plus,mul_le_mul_of_nonneg_left (step_size hn).2
    (Nat.cast_nonneg (α:=ℝ) (width n)),mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr top) z,mul_nonneg z (Nat.cast_nonneg (α:=ℝ) (width n))]

end Diameter250.Initial
end
end

section
/- Improved/Boot.lean -/
/-!
# Advance to the smoothing threshold and finish the initial law
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
open Babai.Alt.Boot

lemma on_block_quick (hn : Tall n) (amp : Ample n) (rad : Tri.cost S ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (low : 4 ≤ k) (mix : Level S r k)
    (kt : k ≤ t) (near : t ≤ k+width n) (top : t ≤ stop n) :
    Reaches (ball S (step n^width n*r)) (Tuples n t) := by
  have h := block hn amp rad (v.small hn.toRoom) far low mix (by omega : t-k ≤ width n) (by omega)
  rw [Nat.add_sub_of_le kt] at h
  exact h

lemma on_block (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^(203/100:ℝ) ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (low : 4 ≤ k) (mix : Level S r k)
    (kt : k ≤ t) (near : t ≤ k+width n) (top : t ≤ stop n) :
    Reaches (ball S (step n^width n*r)) (Tuples n t) :=
  on_block_quick hn amp ((Tri.available hn).trans rad) v far low mix kt near top

lemma run {k : ℕ} {r : ℝ} (quick : EndCost n (9/10000) 8) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^(203/100:ℝ) ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (base : width n ≤ k) (cap : k ≤ stop n+width n)
    (mix : Level S r (min k (stop n))) :
    Outcome S (exp (bill n k)*r) := by
  have u := width_big hn
  have hr : 1 ≤ r := (one_le_rpow hn.one.le (by norm_num)).trans rad
  have p := zero_lt_one.trans_le hr
  rcases le_or_gt (stop n) k with top|low
  · rw [min_eq_right top] at mix
    have e : (n:ℝ) ≤ r := ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))).trans rad
    have rich : Rich S r := le_trans v (volume_le (ball_mono e))
    apply (Later.finish hn quick gen hr rich mix).radius
    apply mul_le_mul_of_nonneg_right _ p.le
    rw [←log_le_iff_le_exp (by have := hn.pos;positivity),log_rpow hn.pos]
    have z : 0 ≤ (stop n:ℝ) - k + width n := by
      have y := Nat.cast_le (α:=ℝ) |>.mpr cap
      rw [Nat.cast_add] at y
      linarith only [y]
    unfold bill
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
      (zero_le_one.trans (height_one n))) z)
  rw [min_eq_left low.le] at mix
  let t := min (k+width n) (stop n)
  have a : k < t := lt_min (by omega) low
  have b : t ≤ stop n := min_le_right _ _
  have c : t ≤ start n := b.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have stepR := le_mul_of_one_le_left p.le (one_le_pow₀ (step_size hn).1 (n:=width n))
  have reach := on_block hn amp rad v far (by omega) mix a.le (min_le_left _ _) b
  rcases Later.renew hn.toRoom quick gen (u.trans base) (hr.trans stepR) (mix.radius stepR) a c reach
    with done|lev
  · rw [←mul_assoc] at done
    exact done.radius (mul_le_mul_of_nonneg_right (charge_last hn low.le) p.le)
  have bound : 1 ≤ log (n:ℝ)^15 * Cheap.boost n k := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [hn.L])) (Cheap.boost_one hn.toLarge)
  have r' := (rad.trans stepR).trans (le_mul_of_one_le_left (le_trans p.le stepR) bound)
  have res := run (k:=k+width n) quick gen hn amp r' v far (by omega) (by omega) lev
  rw [←mul_assoc,←mul_assoc] at res
  exact res.radius (mul_le_mul_of_nonneg_right (charge hn base) p.le)
termination_by stop n - k

lemma first_block (hn : Tall n) (amp : Ample n)
    (v : Rich S (n:ℝ)) (far : Far S) (mix : Level S ((n:ℝ)^(501/100:ℝ)) 4) :
    Level S ((n:ℝ)^(603/100:ℝ)) (width n) := by
  have l := width_big hn
  have w := width_top hn
  have h := on_block hn amp (by
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (203:ℝ)/100 ≤ 501/100)) v far (by decide) mix (by omega : 4 ≤ width n)
    (by omega) w
  have u := w.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have p := hn.pos
  let R := step n^width n*(n:ℝ)^(501/100:ℝ)
  have e := zero_lt_one.trans_le (step_size hn).1
  have z : 0 < R := by unfold R;positivity
  have t : 0 < (width n:ℝ) := Nat.cast_pos.mpr (by omega)
  have reach : Reaches (ball S (12*(width n:ℝ)^2*(2*R+2*R))) (Tuples n (width n)) := by
    apply h.mono
    apply ball_mono
    change R ≤ _
    nlinarith only [z,mul_le_mul_of_nonneg_right (one_le_pow₀
      (Nat.one_le_cast.mpr (by omega : 1 ≤ width n)) (n:=2)) z.le]
  apply (law_of_transport (hn.toLarge.room u) (by positivity) reach).radius
  apply (transport_price hn.toRoom (by omega) z.le (cap_of_start hn.toRoom u)).trans
  unfold R
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow p,log_mul (by positivity) (by positivity),log_pow,log_rpow p,log_rpow p]
  linarith only [width_charge hn,mul_le_mul_of_nonneg_left (step_size hn).2
    (Nat.cast_nonneg (α:=ℝ) (width n)),hn.plus]

end Diameter250.Initial
end
end

section
/- Improved/Moving.lean -/
/-!
# Charging overlapping intervals of radii

Let K(r) be the largest tuple level available at radius r.
To raise K we may need to multiply the radius by 18^6. Volume,
on the other hand, is measured over a factor of 18. Use the potential

    88150 log E(r) + 14100 ∑ i < 6, log K(18^i r).

One shift of the sum leaves just log K(18^6 r) − log K(r).
Thus both contributions can be used in the *same* step. We adjust
the accuracy of the prediction list to the observed volume growth.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Sharp
open Classical
namespace Diameter250.Moving
open Split
variable {n k K : ℕ} {S : Finset (A n)} {r R q : ℝ}

def best (S : Finset (A n)) (r : ℝ) : ℕ :=
  Nat.findGreatest (Level S r) n

lemma Level_best (h : Level S r k) : Level S r (best S r) :=
  Nat.findGreatest_spec (by have := h.1;omega) h

lemma le_best (h : Level S r k) : k ≤ best S r :=
  Nat.le_findGreatest (by have := h.1;omega) h

def height (S : Finset (A n)) (r : ℝ) : ℝ := log (best S r : ℝ)

def strip (S : Finset (A n)) (r : ℝ) : ℝ :=
  ∑ i ∈ range 6, height S (18^i*r)

def potential (S : Finset (A n)) (r : ℝ) : ℝ :=
  88150*log (volume S r) + 14100*strip S r

lemma slide (S : Finset (A n)) (r : ℝ) :
    strip S (18*r) - strip S r = height S (18^6*r) - height S r := by
  have e : strip S (18*r) = ∑ i ∈ range 6, height S (18^(i+1)*r) := by
    apply sum_congr rfl
    intro i _
    rw [pow_succ,mul_assoc]
  have a := sum_range_succ (fun i : ℕ => height S (18^i*r)) 6
  rw [sum_range_succ'] at a
  rw [e,strip]
  simp only [pow_zero,one_mul] at a
  linarith only [a]

lemma initial_size (hn : Room n) (l : Level S r (start n)) :
    10^8 ≤ (best S r:ℝ) := by
  have a : (10000:ℝ)^2 ≤ (best S r:ℝ) := (pow_le_pow_left₀ (by norm_num) hn.L 2).trans
    ((start_sq _).trans (Nat.cast_le.mpr (le_best l)))
  linarith only [a]

lemma at_shift (hn : Room n) (hr : 1 ≤ r) (l : Level S r (start n)) (i : ℕ) :
    1 ≤ (best S (18^i*r):ℝ) ∧ (best S (18^i*r):ℝ) ≤ volume S (18^i*r) := by
  have lev := l.radius (le_mul_of_one_le_left (zero_le_one.trans hr)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 18) (n:=i)))
  exact ⟨le_trans (by norm_num) (initial_size hn lev),(Level_best lev).size⟩

lemma initial (hn : Room n) (hr : 1 ≤ r) (l : Level S r (start n)) :
    0 ≤ potential S r := by
  have a := at_shift hn hr l 0
  rw [pow_zero,one_mul] at a
  have b : 0 ≤ strip S r := sum_nonneg fun i _ => log_nonneg (at_shift hn hr l i).1
  exact add_nonneg (mul_nonneg (by norm_num) (log_nonneg (a.1.trans a.2)))
    (mul_nonneg (by norm_num) b)

lemma ceiling (hn : Room n) (hr : 1 ≤ r) (l : Level S r (start n))
    (small : volume S (18^5*r) < (n:ℝ)^beta) :
    potential S r ≤ (1002/1000)*log n := by
  have cap (t : ℝ) (ht : 0 < t) (top : t ≤ volume S (18^5*r)) :
      log t ≤ beta * log n := by
    rw [←log_rpow hn.pos]
    exact log_le_log ht (top.trans small.le)
  have a := at_shift hn hr l 0
  rw [pow_zero,one_mul] at a
  have x := cap (volume S r) (zero_lt_one.trans_le (a.1.trans a.2))
    (volume_le (ball_mono (le_mul_of_one_le_left (zero_le_one.trans hr)
      (one_le_pow₀ (by norm_num)))))
  have y : strip S r ≤ ∑ _i ∈ range 6, beta * log n := by
    apply sum_le_sum
    intro i hi
    have b := at_shift hn hr l i
    exact cap _ (zero_lt_one.trans_le b.1) (b.2.trans (volume_le (ball_mono
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ
        (mem_range.mp hi))) (zero_le_one.trans hr)))))
  rw [sum_const,card_range,nsmul_eq_mul] at y
  push_cast at y
  unfold potential
  unfold beta reachExponent at x y
  linarith only [x,y,hn.plus]

/-- A linear lower bound convenient at these small relative increments. -/
lemma charge {a g x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hg : 0 ≤ g) (hu : g ≤ 1/1000)
    (h : (1+g)*x ≤ y) : 999/1000*a*g ≤ a*(log y-log x) := by
  have b := Real.log_le_log (by positivity) h
  rw [log_mul (by positivity) hx.ne'] at b
  have d : 999/1000*g ≤ 1-(1+g)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [hg,mul_le_mul_of_nonneg_left hu hg]
  have c := d.trans (one_sub_inv_le_log_of_pos (show 0 < 1+g by positivity))
  rw [mul_comm (999/1000:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [b,c]) ha

lemma full_step (h : Level S r k) (hk : 1 ≤ (k:ℝ)) (hr : 0 ≤ r)
    (high : (1+1/30400)*volume S r ≤ volume S (18*r)) :
    2895/1000 ≤ potential S (18*r)-potential S r := by
  have b := (Level_best h)
  have up : height S r ≤ height S (18^6*r) :=
    log_le_log (zero_lt_one.trans_le (hk.trans (Nat.cast_le.mpr (le_best h))))
      (Nat.cast_le.mpr (le_best (b.radius (le_mul_of_one_le_left hr
        (one_le_pow₀ (by norm_num))))))
  have a := charge (by norm_num : (0:ℝ) ≤ 88150) (zero_lt_one.trans_le (hk.trans h.size))
    (by norm_num : (0:ℝ) ≤ 1/30400) (by norm_num) high
  unfold potential
  linarith only [a,up,slide S r]

lemma next_level (hn : Room n) (hh : cutoff ≤ log (n:ℝ)) (hK : 2 ≤ K)
    {w : A n} {m : ℕ} (plan : Screen S R K w m)
    (pos : 1 ≤ R) (hr : R ≤ r) (h : Level S r (start n))
    (sep : Tight S (36*r)) (small : (best S r:ℝ) < (n:ℝ)^beta)
    (low : volume S (18*r) < (1+1/30400)*volume S r) :
    2895/1000 ≤ potential S (18*r)-potential S r := by
  let k := best S r
  have lev : Level S r k := Level_best h
  have hk : start n ≤ k := le_best h
  have sz : 10^8 ≤ (k:ℝ) := initial_size hn h
  have kp : 0 < (k:ℝ) := by linarith only [sz]
  have p : 0 < volume S r := kp.trans_le lev.size
  have r0 := zero_le_one.trans (pos.trans hr)
  have top : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := small.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num [beta,reachExponent]))
  have inc := plan.increment r hr sep hk top lev
  have rich := plan.usable r hr sep hk top lev
  have ne : 0 ≤ volume S (18*r)-volume S r := sub_nonneg.mpr
    (volume_le (ball_mono (by linarith only [r0])))
  let z : ScalePoint :=
    ⟨30400*(volume S (18*r)-volume S r)/volume S r,
      div_nonneg (by positivity) p.le, (div_le_iff₀ p).2 (by linarith only [low])⟩
  have bill : z.x/30400 * volume S r = volume S (18*r)-volume S r := by
    dsimp [z]
    field_simp
  have fuel : Fuel S r k z :=
    ⟨by linarith only [inc,low,p],bill.ge⟩
  let ζ := advance z / (401/100)
  have near : 1/10^6 ≤ ζ := by unfold ζ advance;linarith only [z.hi]
  have smallζ : ζ ≤ 1/1000 := by unfold ζ advance;linarith only [z.lo]
  have large : 100 ≤ ζ*k := by
    have t := mul_le_mul_of_nonneg_right near kp.le
    linarith only [sz,t]
  let t := ⌊(1+ζ)*(k:ℝ)⌋₊
  have go : (1+99/100*ζ)*k ≤ (t:ℝ) := by
    have lt := Nat.lt_floor_add_one ((1+ζ)*(k:ℝ))
    unfold t
    linarith only [large,lt]
  have kt : k ≤ t := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [large,go])
  have run : Level S (18^6*r) t :=
    Split.jump hn.toLarge (divisor_room z hh) r0 sep hk hK rich lev fuel small kt
      (Nat.floor_le (mul_nonneg (by linarith only [near]) kp.le))
  have a := charge (by norm_num : (0:ℝ) ≤ 88150) p
    (div_nonneg z.lo (by norm_num) : 0 ≤ z.x/30400)
    (by linarith only [z.hi]) (show (1+z.x/30400)*volume S r ≤ volume S (18*r)
      by linarith only [bill])
  have b := charge (by norm_num : (0:ℝ) ≤ 14100) kp
    (by linarith only [near] : 0 ≤ 99/100*ζ) (by linarith only [smallζ])
    (go.trans (Nat.cast_le.mpr (le_best run)))
  change _ ≤ 14100 * (height S (18^6*r)-height S r) at b
  have mix : 2895/1000 ≤ 999/1000*88150*(z.x/30400) + 999/1000*14100*(99/100*ζ) := by
    unfold ζ advance
    norm_num
    linarith only [z.lo,z.hi]
  unfold potential
  rw [←slide S r] at b
  exact mix.trans ((add_le_add a b).trans_eq (by ring))

theorem cost (hn : Room n) (hh : cutoff ≤ log (n:ℝ)) (hK : 2 ≤ K)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ R)
    (h : Level S R (start n)) (powers : Powers n K) (exit : Exits n q) :
    diam S ≤ (n:ℝ)^q * (18:ℝ)^6 * (n:ℝ)^(1002/1000:ℝ) * ((n:ℝ)^(2001/1000:ℝ)*R) := by
  let base := (n:ℝ)^(2001/1000:ℝ)*R
  have rp := zero_le_one.trans hr
  have ub : R ≤ base :=
    le_mul_of_one_le_left rp (one_le_rpow hn.one.le (by norm_num))
  have need : (n:ℝ)*R ≤ base :=
    mul_le_mul_of_nonneg_right ((rpow_one (n:ℝ)).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))) rp
  let factor := (n:ℝ)^q * (18:ℝ)^5
  have eq : (n:ℝ)^q * (18:ℝ)^6 = factor * 18 := by unfold factor;ring
  rw [eq,rpow_def_of_pos hn.pos (1002/1000),mul_comm (log (n:ℝ))]
  have fp : 0 ≤ factor := by unfold factor;positivity
  have ok := hr.trans ub
  refine Radius.account (X:=ℝ) (r:=id) (P:=potential S) (good:=fun r => base ≤ r)
    (by norm_num : (1:ℝ) ≤ 18) fp (fun _ z => rp.trans (ub.trans z)) ?_
    base le_rfl (initial hn ok (h.radius ub)) (mul_nonneg (by norm_num) hn.plus.le)
  intro r top hard
  change base ≤ r at top
  change factor*r < diam S at hard
  have high := ok.trans top
  have r0 := zero_le_one.trans high
  have dr : r ≤ 18^5*r := le_mul_of_one_le_left r0 (by norm_num)
  have lev := h.radius (ub.trans top)
  have hbig : volume S (18^5*r) < (n:ℝ)^beta := by
    by_contra! fail
    apply hard.not_ge
    unfold factor
    rw [mul_assoc]
    exact exit.high gen (high.trans dr) (lev.radius dr) fail
  have hi : (best S r:ℝ) < (n:ℝ)^beta :=
    ((Level_best lev).size.trans (volume_le (ball_mono dr))).trans_lt hbig
  have gain : 2895/1000 ≤ potential S (18*r) - potential S r := by
    rcases le_or_gt ((1+1/30400)*volume S r) (volume S (18*r)) with highE|lowE
    · exact full_step (Level_best lev) (le_trans (by norm_num) (initial_size hn lev)) r0 highE
    have hD : (n:ℝ)^q*r < diam S := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (rpow_pos_of_pos hn.pos q).le (by norm_num : (1:ℝ) ≤ 18^5)) r0) hard
    have sep := exit.sep gen high lev hD
    obtain ⟨w,m,p⟩ := powers rp h (sep.mono ((need.trans top).trans (by linarith only [r0])))
    exact next_level hn hh hK p ok top lev sep hi lowE
  refine ⟨ceiling hn high lev hbig,18*r,top.trans (by linarith only [r0]),le_rfl,
    by linarith only [gain],mul_le_mul_of_nonneg_right ?_ r0⟩
  exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 18)).mp (step_log.trans gain)

end Diameter250.Moving
end
end
