import Six.CostWalk
import Six.BlockRound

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
