import Formation.Step30
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/BlockEntropy.lean -/
/-!
# Cost at the chosen radius

The grid price and the actual rounded recursion imply the coefficient in
paper.tex, lines 2820–2833. The only loss is from the uncompleted powers
of the initial block and is bounded by 131072 divided by the final tuple size.
-/

namespace Six.BlockEntropy
open Real Six.BlockNext Six.BlockGrid Six.BlockRound Six.BlockRatio

private theorem combine {s v r y W X S' A E L T : ℝ}
    (hs : 0 < s) (hv : 0 < v) (hS : 0 < S') (hr : 0 ≤ r)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hW' : W ≤ 1)
    (he : 0 ≤ E) (he' : E ≤ L) (hry : r / s ≤ 1.015 * y)
    (hprice : 0.447 * (1.015 * y / 3.05) ^ A ≤ W * X * S' ^ A)
    (hratio : X * (S' * s / v) ^ A - E ≤ T) :
    0.447 * (r / (3.05 * v)) ^ A - L ≤ W * T := by
  have hrv : r / (3.05*v) ≤ (1.015*y/3.05) * (s/v) := by
    have h := (div_le_iff₀ hs).mp hry
    calc
      r / (3.05*v) ≤ (1.015*y*s) / (3.05*v) :=
        div_le_div_of_nonneg_right h (by positivity)
      _ = _ := by ring
  have hy : 0 ≤ 1.015*y/3.05 :=
    div_nonneg ((div_nonneg hr hs.le).trans hry) (by norm_num)
  calc
    0.447 * (r / (3.05*v)) ^ A - L
        ≤ 0.447 * ((1.015*y/3.05) * (s/v)) ^ A - L :=
      sub_le_sub (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hrv hA) (by norm_num)) le_rfl
    _ = 0.447 * (1.015*y/3.05) ^ A * (s/v) ^ A - L := by
      rw [Real.mul_rpow hy (by positivity), mul_assoc]
    _ ≤ W * X * S' ^ A * (s/v) ^ A - W*E :=
      sub_le_sub (mul_le_mul_of_nonneg_right hprice (by positivity))
        ((mul_le_of_le_one_left he hW').trans he')
    _ = W * (X * (S' * s / v) ^ A - E) := by
      rw [mul_div_assoc, Real.mul_rpow hS.le (by positivity)]
      ring
    _ ≤ W * T := mul_le_mul_of_nonneg_left hratio hW

private theorem probability_bounds (i : Fin 4) {y : ℝ} (hy : 4 ≤ y) :
    0 ≤ 0.49999 * (1 - 1 / P i y) ∧ 0.49999 * (1 - 1 / P i y) ≤ 1 := by
  have hp : 1 ≤ P i y := le_trans (by norm_num) (P_lower i hy)
  have hq := div_le_self zero_le_one hp
  have hq' : 0 ≤ 1 / P i y := div_nonneg zero_le_one (zero_le_one.trans hp)
  constructor <;> linarith only [hq, hq']

theorem entropy_ratio_of_grid {i j q : Fin 4} {s v r y : ℝ} {N : ℕ} {t : ℕ → ℕ} {β : ℝ}
    (hs : 0 < s) (hy : 4 ≤ y) (hys : y ≤ r / s) (hry : r / s < 1.015 * y)
    (hb : 0 ≤ β) (hbB : β ≤ B i) (ht : minimumSize ≤ t (d i)) (hN : 0 < N)
    (hstep : ∀ w, d i ≤ w → w < M i →
      t (w+1) = ⌈(1 + β / ((w : ℝ)+1)) * (t w : ℝ)⌉₊)
    (h : Tail j (scale i q * s) (t (M i)) v N)
    (hgrid : 0.447 * (1.015 * y / 3.05) ^ a j <
        0.49999 * (1 - 1 / P i y) *
          (G (d i) (2 * trials i y) (B i) / G (d i) (M i) (B i)) * scale i q ^ a j) :
    0.447 * (r / (3.05 * v)) ^ a j - 131072 / (N : ℝ) ≤
      0.49999 * (1 - 1 / P i y) * ((t (2 * trials i y) : ℝ) / (N : ℝ)) := by
  have hs' := mul_pos (scale_pos i q) hs
  have h0 := ht.trans (block_mono_ceil (d_lt_M i).le hb hstep)
  have hv := (cumulative hs' h0 h).2.1
  have hr : 0 ≤ r := by
    have hr' := (le_div_iff₀ hs).mp (hy.trans hys)
    exact le_trans (by positivity) hr'
  obtain ⟨hdk, hkM⟩ := trials_range i y
  have hratio := tuple_ratio hs' hb hbB ht hN hstep hdk hkM h
  obtain ⟨hp, hp'⟩ := probability_bounds i hy
  have herr : ((M i - 2 * trials i y : ℕ) : ℝ) ≤ 131072 := by
    exact_mod_cast (Nat.sub_le (M i) (2 * trials i y)).trans (M_le i)
  exact combine hs hv (scale_pos i q) hr (a_nonneg j) hp hp' (by positivity)
    (div_le_div_of_nonneg_right herr (by positivity)) hry.le hgrid.le hratio


/-- A sequence of blocks through a fixed final index `J`. All tuple sizes
are generated from the preceding block's final power. -/
structure Chain (J : ℕ) (row : ℕ → Fin 4) (s β : ℕ → ℝ) (t : ℕ → ℕ → ℕ) : Prop where
  radius_pos : 0 < s 0
  start : minimumSize ≤ t 0 (d (row 0))
  row_le : ∀ k, k < J → row k ≤ row J
  radius_step : ∀ k, k < J → s (k+1) = scale (row k) (row (k+1)) * s k
  rate : ∀ k, k < J → 0 ≤ β k ∧ β k ≤ B (row k)
  power : ∀ k, k < J → ∀ w, d (row k) ≤ w → w < M (row k) →
    t k (w+1) = ⌈(1 + β k / ((w : ℝ)+1)) * (t k w : ℝ)⌉₊
  join : ∀ k, k < J → t (k+1) (d (row (k+1))) = t k (M (row k))

variable {J : ℕ} {row : ℕ → Fin 4} {s β : ℕ → ℝ} {t : ℕ → ℕ → ℕ}

theorem Chain.bounds (c : Chain J row s β t) (k : ℕ) (hk : k ≤ J) :
    0 < s k ∧ minimumSize ≤ t k (d (row k)) := by
  induction k with
  | zero => exact ⟨c.radius_pos, c.start⟩
  | succ k ih =>
    obtain ⟨hs, ht⟩ := ih (Nat.le_of_succ_le hk)
    rw [c.radius_step k hk, c.join k hk]
    exact ⟨mul_pos (scale_pos _ _) hs, ht.trans
      (block_mono_ceil (d_lt_M _).le (c.rate k hk).1 (c.power k hk))⟩

theorem Chain.tail (c : Chain J row s β t) {b : ℕ} (hb : b < J) :
    Tail (row J) (scale (row b) (row (b+1)) * s b) (t b (M (row b)))
      (s J) (t J (d (row J))) := by
  suffices ∀ k, b + 1 ≤ k → k ≤ J →
      Tail (row J) (scale (row b) (row (b+1)) * s b) (t b (M (row b)))
        (s k) (t k (d (row k))) from this J hb le_rfl
  intro k hbk
  induction hbk with
  | refl =>
    intro _
    rw [c.radius_step b hb, c.join b hb]
    exact .start
  | @step k _ ih =>
    intro hk
    rw [c.radius_step k hk, c.join k hk]
    exact .more (c.row_le k hk) (row (k+1)) (u := t k) (ih (Nat.le_of_succ_le hk))
      (c.rate k hk).1 (c.rate k hk).2 (c.power k hk)

theorem minimumSize_pos : 0 < minimumSize := by
  have h : BlockAux.rowCutoff 0 ≤ BlockAux.cutoff :=
    Finset.le_sup (Finset.mem_univ (0 : Fin 4))
  exact lt_of_lt_of_le (Nat.succ_pos _) (h.trans (le_max_left _ _))


theorem Chain.levels (c : Chain J row s β t) {b k : ℕ}
    (hb : b < J) (hd : d (row b) ≤ k) (hm : k ≤ M (row b)) :
    1 ≤ t b k ∧ t b k ≤ t J (d (row J)) := by
  obtain ⟨hs, ht⟩ := c.bounds b hb.le
  have h0 := block_mono_ceil (t := t b) hd (c.rate b hb).1
    (fun w hw hw' => c.power b hb w hw (hw'.trans_le hm))
  have h1 := block_mono_ceil (t := t b) hm (c.rate b hb).1
    (fun w hw hw' => c.power b hb w (hd.trans hw) hw')
  have h2 := (cumulative (mul_pos (scale_pos _ _) hs) (ht.trans (h0.trans h1)) (c.tail hb)).1
  exact ⟨minimumSize_pos.trans_le (ht.trans h0), h1.trans h2⟩

/-- The mesh choice alone converts the block's mean square displacement
estimate into the form used for the 36 independent draws. -/
theorem moment_scale {i : Fin 4} {s r y : ℝ} (hs : 0 < s) (hy : 4 ≤ y)
    (hys : y ≤ r / s) (m : ℕ) :
    ((m:ℝ)+1) * (trials i y : ℝ) / (d i : ℝ) * s ^ 2 ≤
      ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y^2)) * r ^ 2 := by
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hy' : 0 < y := by linarith
  have hr := (le_div_iff₀ hs).mp hys
  have hsqr := pow_le_pow_left₀ (mul_pos hy' hs).le hr 2
  apply le_trans _ (mul_le_mul_of_nonneg_left hsqr (by positivity :
    0 ≤ ((m:ℝ)+1) * ((trials i y : ℝ) / ((d i : ℝ) * y^2))))
  exact le_of_eq (by field_simp)


/-- Finite entropy price with the exact cap, mesh, partial block and tail
of the paper. Here `s` is the radius of the chosen earlier block and `v`
is the final block radius. -/
theorem entropy_ratio {i j q : Fin 4} {s v r y : ℝ} {N : ℕ} {t : ℕ → ℕ} {β : ℝ}
    (hij : i ≤ j) (hs : 0 < s) (hy : 4 ≤ y) (hys : y ≤ r / s)
    (hry : r / s < 1.015 * y) (hr : r / s < 4 * scale i q)
    (hb : 0 ≤ β) (hbB : β ≤ B i) (ht : minimumSize ≤ t (d i)) (hN : 0 < N)
    (hstep : ∀ w, d i ≤ w → w < M i →
      t (w+1) = ⌈(1 + β / ((w : ℝ)+1)) * (t w : ℝ)⌉₊)
    (h : Tail j (scale i q * s) (t (M i)) v N) :
    0.447 * (r / (3.05 * v)) ^ a j - 131072 / (N : ℝ) ≤
      0.49999 * (1 - 1 / P i y) * ((t (2 * trials i y) : ℝ) / (N : ℝ)) :=
  entropy_ratio_of_grid hs hy hys hry hb hbB ht hN hstep h
    (BlockPrice.grid hij hy (S_le_scale i q) (hys.trans hr.le))

/-- The construction chooses the grid point and block index. The selected
level lies between one and the current level. -/
theorem entropy_window (c : Chain J row s β t) (hj : 200 ≤ J) {r : ℝ}
    (hr : Real.exp (-100) * BlockGrid.radius (s J) (row J) ≤ r)
    (hr' : r ≤ BlockGrid.radius (s J) (row J)) :
    ∃ b h : ℕ, J - 200 ≤ b ∧ b < J ∧ h < 280 ∧
      4 ≤ mesh h ∧ mesh h ≤ r / s b ∧ r / s b < 1.015 * mesh h ∧
      1 ≤ t b (2 * trials (row b) (mesh h)) ∧
      t b (2 * trials (row b) (mesh h)) ≤ t J (d (row J)) ∧
      0.447 * (r / (3.05 * s J)) ^ a (row J) - 131072 / (t J (d (row J)) : ℝ) ≤
        0.49999 * (1 - 1 / P (row b) (mesh h)) *
          ((t b (2 * trials (row b) (mesh h)) : ℝ) / (t J (d (row J)) : ℝ)) := by
  obtain ⟨b, hb₀, hb, _, hlow, hhigh⟩ :=
    latest hj (fun k hk => (c.bounds k hk).1) c.radius_step hr hr'
  obtain ⟨h, hh, hy, hy'⟩ := mesh_exists hlow
    (hhigh.trans_le (mul_le_mul_of_nonneg_left (scale_bounds _ _).2 (by norm_num)))
  obtain ⟨hk, hk'⟩ := trials_range (row b) (mesh h)
  obtain ⟨ht₀, ht₁⟩ := c.levels hb hk hk'
  obtain ⟨hs, ht⟩ := c.bounds b hb.le
  obtain ⟨hβ, hB⟩ := c.rate b hb
  have hN := minimumSize_pos.trans_le (c.bounds J le_rfl).2
  exact ⟨b, h, hb₀, hb, hh, mesh_ge h, hy, hy', ht₀, ht₁,
    entropy_ratio (c.row_le b hb) hs (mesh_ge h) hy hy' hhigh hβ hB ht hN
      (c.power b hb) (c.tail hb)⟩

end Six.BlockEntropy
end

section
/- Six/BlockEarly.lean -/
/-!
# The stopping volume covers the first 200 blocks

This is the short initial range in paper.tex, line 2807, for the two
starts of lines 3236–3246. There is a margin of at least 0.001 between
the exponent of the stopping radius and the starting radius.
-/

namespace Six.BlockEarly
open Real Six.BlockNext Six.BlockGrid Six.BlockRatio Six.BlockEntropy

/-- The threshold for the rounded recursion is independent of n. Both
starts exceed it once `log n` is this large. -/
theorem initial_large {n x : ℝ} (hn : 0 < n) (hx : 0.01 ≤ x)
    (hL : 300^3 * (minimumSize : ℝ) ≤ log n) :
    minimumSize ≤ ⌊n^x / (log n)^2⌋₊ := by
  have hmin : 0 < (minimumSize : ℝ) := Nat.cast_pos.mpr minimumSize_pos
  have hp : 0 < log n := lt_of_lt_of_le (by positivity) hL
  have hxL : log n / 300 ≤ Real.exp (log n * x / 3) := by
    have h := Real.add_one_le_exp (log n * x / 3)
    linarith only [h, mul_le_mul_of_nonneg_left hx hp.le]
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
  calc
    (minimumSize : ℝ) * (log n)^2 ≤ (log n / 300)^3 := by
      linarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg (log n))]
    _ ≤ Real.exp (log n * x / 3)^3 := pow_le_pow_left₀ (by positivity) hxL 3
    _ = n ^ x := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hn]
      congr 1
      push_cast
      ring

private theorem small_growth (i : Fin 4) : S i ^ a i ≤ 1.8 := by
  have hs : S i ≤ (1.8 : ℝ) ^ (6 : ℕ) := by fin_cases i <;> norm_num [S]
  have he : ((6 : ℕ) : ℝ) * a i ≤ 1 := by fin_cases i <;> norm_num [a]
  refine (Real.rpow_le_rpow (S_pos i).le hs (a_nonneg i)).trans ?_
  rw [← Real.rpow_natCast_mul (by norm_num)]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) he).trans (Real.rpow_one _).le

variable {J : ℕ} {row : ℕ → Fin 4} {s β : ℕ → ℝ} {t : ℕ → ℕ → ℕ}

/-- The artificial doubling at a row transition does not affect tuple sizes. -/
theorem levels (c : Chain J row s β t) (k : ℕ) (hk : k ≤ J) :
    (t k (d (row k)) : ℝ) ≤ (1.8 : ℝ)^k * (t 0 (d (row 0)) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hj := Nat.le_of_succ_le hk
    have hprev := ih hj
    have hst := full (i := row k) le_rfl (row k) (c.rate k hk).1 (c.rate k hk).2
      (c.bounds k hj).2 (c.power k hk)
    simp only [scale, ite_true] at hst
    rw [c.join k hk, pow_succ', mul_assoc]
    exact hst.trans (mul_le_mul (small_growth _) hprev (by positivity) (by norm_num))

private theorem cap {L x : ℝ} (hL : (10 : ℝ)^60 ≤ L) (hx : 0 ≤ x)
    (i : Fin 4) (hj : J < 200) {u : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ (1.8 : ℝ)^J * (⌊x / L^2⌋₊ : ℝ)) :
    (nu i + 0.0001) * u * L ≤ x := by
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have him : nu i + 0.0001 ≤ 2 := by fin_cases i <;> norm_num [nu]
  have h1 : (1.8 : ℝ)^J ≤ (1.8 : ℝ)^200 := pow_le_pow_right₀ (by norm_num) hj.le
  have h2 : 2 * (1.8 : ℝ)^200 ≤ L := le_trans (by norm_num) hL
  have hfloor := Nat.floor_le (show 0 ≤ x / L^2 by positivity)
  have hlim := hu'.trans (mul_le_mul h1 hfloor (by positivity) (by positivity))
  calc
    (nu i + 0.0001) * u * L ≤ 2 * ((1.8 : ℝ)^200 * (x / L^2)) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul him hlim hu (by norm_num)) hp.le
    _ = (2 * (1.8 : ℝ)^200) * (x / L) := by field_simp
    _ ≤ L * (x / L) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = x := mul_div_cancel₀ x hp.ne'

private theorem start_radius {n σ u : ℝ} (hn : 0 < n) (hL : 10^60 ≤ log n)
    (hgap : u + 0.001 ≤ σ) : n ^ u * 180 ≤ n ^ σ := by
  have hlog : log 180 ≤ 179 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 180 by norm_num)]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by norm_num), Real.log_rpow hn, Real.log_rpow hn]
  have hp : 0 ≤ log n := le_trans (by norm_num) hL
  linarith only [hlog, hL, mul_le_mul_of_nonneg_left hgap hp]

private theorem denominator (i : Fin 4) : D i * Real.sqrt (d i) ≤ 180 := by
  have h1 : D i ≤ 15 := by fin_cases i <;> norm_num [D]
  have h2 : (d i : ℝ) ≤ 128 := by exact_mod_cast d_le i
  have h3 : Real.sqrt (d i) ≤ 12 := by
    nlinarith only [h2, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (d i))]
  exact le_trans (mul_le_mul h1 h3 (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)

/-- The volume condition used for conditioning the next walk, for all
indices before the long-range entropy estimate applies. -/
theorem early (c : Chain J row s β t) (hj : J < 200)
    {n x σ u : ℝ} (hn : 0 < n) (hL : 10^60 ≤ log n) (hgap : u + 0.001 ≤ σ)
    (hs : s 0 = n ^ σ) (ht : t 0 (d (row 0)) = ⌊n ^ x / (log n)^2⌋₊)
    {E : ℝ → ℝ} (hE : Monotone E) (hstop : n ^ x ≤ E (n ^ u)) :
    (nu (row J) + 0.0001) * (t J (d (row J)) : ℝ) * log n ≤
      E (s J / (D (row J) * Real.sqrt (d (row J)))) := by
  have hlim := levels c J le_rfl
  rw [ht] at hlim
  refine (cap hL (by positivity) _ hj (by positivity) hlim).trans (hstop.trans (hE ?_))
  have hstep := scale_growth (fun k hk => (c.bounds k hk).1) c.radius_step (Nat.zero_le J)
  have hd := d_pos (row J)
  have hD := D_pos (row J)
  rw [le_div_iff₀ (by positivity)]
  calc
    n^u * (D (row J) * Real.sqrt (d (row J))) ≤ n^u * 180 :=
      mul_le_mul_of_nonneg_left (denominator _) (by positivity)
    _ ≤ n^σ := start_radius hn hL hgap
    _ = s 0 := hs.symm
    _ ≤ 2^(J-0) * s 0 := le_mul_of_one_le_left c.radius_pos.le (one_le_pow₀ (by norm_num))
    _ ≤ s J := hstep

end Six.BlockEarly
end

section
/- Six/BlockReady.lean -/
/-!
# The state of the last walk

Paper.tex 2741–2804 and 3244–3308. All estimates in Ready concern the
same law and the common test vector of the reduction. The input to each
successive transition consists of the ball volume, the harmonic spectrum
and the cycle and tensor estimates at the actual rounded tuple sizes.
-/

namespace Six.BlockReady

open Real GroupDiameter Babai.Alt Diameter250 OnAlt CostWalk BlockNext
    WalkCondition WalkOrbit WalkPotential WalkTraceLate WithLp

noncomputable section

variable {n k t : ℕ}

structure Ready (z : OnAlt.Vector n k) (x s : ℝ) (t : ℕ) (ν : A n → ℝ) : Prop where
  lower : 0.0147 ≤ x
  upper : x ≤ 0.128
  level : x = Block.level (log n) t
  size : BlockRatio.minimumSize ≤ t
  pos : 0 < t
  law : IsLaw ν
  trace : fixedTrace (Tuple n t) (power (gram ν) (d (index x))) ≤ 3/2
  atom : gram ν 1 ≤ exp (-(nu (index x) * (t * log (n : ℝ))))
  quadratic : StepBound (meanOp (TraceFinal.copies (A n) k) (gram ν)) (toLp 2 z)
    (s ^ 2 / d (index x))
  displacement : ∑ g, power (gram ν) (d (index x)) g * TraceFinal.D z g ^ 2 ≤ s ^ 2

structure Ball (z : OnAlt.Vector n k) (x s : ℝ) (t : ℕ) (W : Finset (A n)) : Prop where
  nonempty : W.Nonempty
  symm : ∀ g ∈ W, g⁻¹ ∈ W
  volume : Real.exp ((nu (index x) + 0.0001) * (t * Real.log (n : ℝ))) ≤ W.card
  radius : ∀ g ∈ W, TraceFinal.D z g ^ 2 ≤ s ^ 2 / (D (index x) ^ 2 * d (index x))

variable {z : OnAlt.Vector n k} {x s ρ : ℝ} {ν : A n → ℝ} {W : Finset (A n)}

def Data (ν : A n → ℝ) (x ρ : ℝ) (t : ℕ) : Prop :=
  let i := index x
  let β := Block.beta i ρ x
  let T := sizes i ρ x t
  Nonempty (Spectrum n ν i β T) ∧
  ∀ m, d i ≤ m → m < M i → F n ν (T m) m ≤ 3/2 →
    Nonempty (WalkMean.CycleData n (log n) ρ x (power (gram ν) m 1) β m (T m)
      (F n ν (WalkLate.level β m (T m)) (m+1)))

theorem active (hn : Room n) (h : Ready z x s t ν) (hx : 0.125 ≤ x) : Active z x s := by
  have ht := tuple_third hn.one (by linarith only [hn.long]) h.pos (h.level ▸ h.upper)
  have htn : t ≤ n := by omega
  have hlarge := Nat.ceil_le.mp (terminal_size hn.one h.pos (hx.trans_eq h.level))
  have past := (BlockGram.threshold (by linarith only [hn.long]) htn hlarge).1
  obtain ⟨μ,hm,hmix,hpd,hk⟩ := BlockGram.law htn h.law h.trace
  refine ⟨μ,t,h.level,past,hpd,hk,hmix,?_⟩
  rw [Energy, TraceFinal.energy_eq, hm]
  exact h.displacement

theorem traces (hn : Room n) (h : Ready z x s t ν) (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808)
    (data : Data ν x ρ t) :
    ∀ m, d (index x) ≤ m → m ≤ M (index x) →
      F n ν (sizes (index x) ρ x t m) m ≤ 3 / 2 ∧
      (d (index x) < m → F n ν (sizes (index x) ρ x t m) m ≤ 3 / 2 - 1 / 524288) := by
  obtain ⟨⟨spec⟩, cycles⟩ := data
  refine block_traces h.law (by linarith only [hn.long])
    (by linarith only [h.upper,hl]) hr h.lower ?_ rfl ?_ (sizes_step _ _ _ _)
    ?_ ?_ spec cycles
  · rw [sizes_base, h.level, Block.level, div_mul_cancel₀ _ hn.plus.ne']
  · rw [sizes_base]
    exact (le_max_left _ _).trans h.size
  · rw [sizes_base]
    exact h.trace
  · rw [sizes_base]
    exact h.atom

private theorem T_lower (hn : Room n) (ht : 0 < t) :
    2 ≤ (t : ℝ) * log (n : ℝ) := by
  have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  linarith only [hn.long, le_mul_of_one_le_left hn.plus.le h1]

private theorem copies_mul (g u : A n) (w : TraceFinal.Space (A n) k) :
    TraceFinal.copies (A n) k (g*u) w =
      TraceFinal.copies (A n) k g (TraceFinal.copies (A n) k u w) := by
  rw [map_mul]
  rfl

/-- A fixed cutoff suffices since the numerical trace margin in every
nonempty power block is uniform, at least 1/524288. -/
theorem begin_walk (hn : Room n) (hs : 0 < s) (hl : 0.0147 ≤ x) (hu : x ≤ 0.128)
    (he : x = Block.level (log n) t) (ht : BlockRatio.minimumSize ≤ t)
    (hi : IsLaw ν) (volume : Ball z x s t W)
    (hc : ∑ g, ν g * TraceFinal.D z g ^ 2 ≤ 0.04 * (s ^ 2 / d (index x)))
    (htrace : fixedTrace (Tuple n t) (gram ν) ≤ 5/4) :
    Ready z x s t (initialLaw (TraceFinal.copies (A n) k) (toLp 2 z) W ν (index x) s 262144) := by
  have hp := BlockEntropy.minimumSize_pos.trans_le ht
  obtain ⟨hz, _, tr, atom, quad, cost⟩ := initial_law (TraceFinal.copies (A n) k)
    copies_mul (Tuple n t) (j := index x) (k := 262144) (z := toLp 2 z)
    hi volume.nonempty volume.symm hs (by norm_num) (T_lower hn hp)
    volume.volume volume.radius hc htrace
  exact ⟨hl, hu, he, ht, hp, hz, tr, atom, quad, cost⟩

abbrev target (n : ℕ) (x ρ : ℝ) (t : ℕ) : ℝ :=
  Block.level (log n) (nextSize (index x) ρ x t)

abbrev next_radius (n : ℕ) (x ρ : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  scale (index x) (index (target n x ρ t)) * s

theorem grows (hn : Room n) (h : Ready z x s t ν) (hl : 0.524 ≤ ρ) :
    x < target n x ρ t := by
  have hp : 0 < sizes (index x) ρ x t (d (index x)) := by rw [sizes_base]; exact h.pos
  exact (Block.step (by linarith only [hn.long]) (by linarith only [hl])
    (by linarith only [h.lower]) (by rw [sizes_base]; exact h.level)
    hp (sizes_step (index x) ρ x t)).1

theorem advance (hn : Room n) (h : Ready z x s t ν) (hs : 0 < s) (hx : x < 0.125)
    (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808) (data : Data ν x ρ t)
    (volume : Ball z (target n x ρ t) (next_radius n x ρ t s) (nextSize (index x) ρ x t) W) :
    Ready z (target n x ρ t) (next_radius n x ρ t s) (nextSize (index x) ρ x t)
      (nextLaw (TraceFinal.copies (A n) k) (toLp 2 z) W ν (index x)
        (index (target n x ρ t)) s 262144) := by
  have hxy := grows hn h hl
  have hij := index_mono hxy.le
  have hx' : 0 < x := by linarith only [h.lower]
  have hp : 0 < ρ := by linarith only [hl]
  have hu : target n x ρ t ≤ 0.128 := by
    have hadv := advance_size (ρ := ρ) (index x) h.pos h.level
    have hh := overshoot hn.plus hp hx' hadv
    have he : 262144 / log (n : ℝ) ≤ 0.003 := by
      rw [div_le_iff₀ hn.plus]
      linarith only [hn.long]
    unfold target
    linarith only [hx, hh, he]
  have iht := d_lt_M (index x)
  have hb : 0 ≤ Block.beta (index x) ρ x := le_min (by positivity) (B_pos _).le
  have hm := BlockRound.block_mono_ceil iht.le hb (sizes_step (index x) ρ x t)
  rw [sizes_base] at hm
  have htr := (traces hn h hl hr data _ iht.le le_rfl).2 iht
  have ht : 0 < nextSize (index x) ρ x t := h.pos.trans_le hm
  obtain ⟨hz, _, tr, atom, quad, cost⟩ := next_law (TraceFinal.copies (A n) k)
    copies_mul (Tuple n (nextSize (index x) ρ x t)) (k := 262144) (z := toLp 2 z)
    hij h.law volume.nonempty volume.symm hs (by norm_num) (T_lower hn ht)
    volume.volume volume.radius h.quadratic htr (by norm_num)
  exact ⟨h.lower.trans hxy.le, hu, rfl, h.size.trans hm, ht, hz, tr, atom, quad, cost⟩

end
end Six.BlockReady
end

section
/- Six/BlockSupport.lean -/
/-! The fixed-letter test covers all powers, paper.tex 2766–2772, 2788–2792. -/

namespace Six.BlockSupport
open Real Babai.Alt Diameter250 BlockNext WalkCondition WalkOrbit WithLp

variable {n k : ℕ} {s : ℝ}

private theorem one (z : OnAlt.Vector n k) : TraceFinal.D z 1 = 0 := by
  rw [TraceFinal.D, map_one]
  change ‖toLp 2 z - toLp 2 z‖ = 0
  simp

private theorem sub (z : OnAlt.Vector n k) (g u : A n) :
    TraceFinal.D z (g⁻¹ * u) ≤ TraceFinal.D z g + TraceFinal.D z u :=
  (TraceFinal.D_mul z _ _).trans_eq (by rw [TraceFinal.D_inv])

private theorem large (hn : Room n) : (262144 : ℝ) ^ 2 ≤ (n : ℝ) ^ (0.002 : ℝ) := by
  rw [Real.rpow_def_of_pos hn.pos]
  linarith only [Real.add_one_le_exp (log (n : ℝ) * 0.002), hn.long]

theorem first (hn : Room n) (hs : 0 < s) (z : OnAlt.Vector n k)
    (W : Finset (A n)) (μ : A n → ℝ) (j : Fin 4) (m : ℕ) (hm : m ≤ M j) :
    LengthBound (TraceFinal.D z)
      (power (gram (initialLaw (TraceFinal.copies (A n) k) (toLp 2 z) W μ j s 262144)) m)
      (s * (n : ℝ) ^ (0.002 : ℝ)) := by
  apply LengthBound.mono _ (mul_le_mul_of_nonneg_left (large hn) hs.le)
  exact initial_support _ hs le_rfl (one z) (TraceFinal.D_mul z)
    (sub z) (fun _ => rfl) hm

theorem next (hn : Room n) (hs : 0 < s) (z : OnAlt.Vector n k)
    (W : Finset (A n)) (μ : A n → ℝ) (i j : Fin 4) (m : ℕ) (hm : m ≤ M j) :
    LengthBound (TraceFinal.D z)
      (power (gram (nextLaw (TraceFinal.copies (A n) k) (toLp 2 z) W μ i j s 262144)) m)
      (scale i j * s * (n : ℝ) ^ (0.002 : ℝ)) := by
  apply LengthBound.mono _ (mul_le_mul_of_nonneg_left (large hn) (mul_pos (scale_pos i j) hs).le)
  exact next_support _ hs le_rfl (one z) (TraceFinal.D_mul z)
    (sub z) (fun _ => rfl) hm

theorem dichotomy (z : OnAlt.Vector n k) (μ : A n → ℝ) (j : Fin 4) (ρ : ℝ)
    (hs : ∀ m ≤ M j, LengthBound (TraceFinal.D z)
      (power (gram μ) m) (s * (n : ℝ) ^ (0.002 : ℝ))) :
    (∃ g : A n, g ≠ 1 ∧ TraceFinal.D z g ≤ s * (n : ℝ) ^ (0.002 : ℝ) ∧
      (n : ℝ) ^ ρ ≤ (Finset.univ.filter (fun u : Fin n => g.val u = u)).card) ∨
    ∀ m ≤ M j, ∀ g : A n, g ≠ 1 → power (gram μ) m g ≠ 0 →
      ((Finset.univ.filter (fun u : Fin n => g.val u = u)).card : ℝ) < (n : ℝ) ^ ρ := by
  by_cases h : ∃ g : A n, g ≠ 1 ∧ TraceFinal.D z g ≤ s * (n : ℝ) ^ (0.002 : ℝ) ∧
      (n : ℝ) ^ ρ ≤ (Finset.univ.filter (fun u : Fin n => g.val u = u)).card
  · exact Or.inl h
  · exact Or.inr fun m hm g hg hp => lt_of_not_ge fun ge => h ⟨g, hg, hs m hm g hp, ge⟩

end Six.BlockSupport
end

section
/- Six/WalkThirtySix.lean -/
/-! The thirty-six independent draws in paper.tex lines 2817–2830, retained
in line 3246. We use the probability tail bound for each product and derive the
coefficient involving P* without an asymptotic entropy hypothesis. -/

noncomputable section
namespace Six.WalkThirtySix

open Finset Real Six.WalkList Six.WalkKernel Six.WalkCondition Six.WalkOrbit

/-- Success mass from a linear upper bound on the probability of a long word.
The number 666 is the sum of the integers 1 through 36. -/
def Pstar (a : ℝ) : ℝ := 36 - 666*a

private theorem finish {A P D H : ℝ} (ha : 0 ≤ A) (hp : 15 ≤ P)
    (hl : 0.499998 * A ≤ H) (hcost : 36 * log 3 ≤ 0.00005 * A)
    (h : D < H → H + P*(H-D) - 36*log 3 ≤ A) :
    0.49999 * (1 - 1/P) * A ≤ D := by
  have hp' : 0 < P := by linarith
  by_cases hd : D < H
  · apply le_of_mul_le_mul_left _ hp'
    rw [show P * (0.49999 * (1 - 1/P) * A) = 0.49999 * (P-1) * A by
          field_simp]
    linarith only [mul_le_mul_of_nonneg_left hl hp'.le,
      mul_le_mul_of_nonneg_right hp ha,hl,hcost,h hd,ha]
  · have h1 : 1 - 1/P ≤ 1 := sub_le_self _ (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 ha
    linarith only [h2,ha,hl,hd]

variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X] [MulAction G X]
/-- A finite action, a uniform initial point in S and 36 independent draws. -/
theorem action_list (S : Finset X) [Nonempty S] {B : Finset G}
    (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    (htrace : fixedTrace X (gram μ) ≤ 3/2)
    {a : ℝ} (hc : ∀ m : ℕ, m < 36 →
      1 - ((m:ℝ)+1)*a ≤ retained B (power μ (m+1)))
    (hp : 15 ≤ Pstar a)
    {A D : ℝ} (ha : log (Fintype.card X) ≤ A)
    (hb : 0.499998 * A ≤ log (S.card : ℝ)) (hl : 36 * log 3 ≤ 0.00005 * A)
    (hD : ∀ y, ((images S B y).card : ℝ) ≤ exp D) :
    0.49999 * (1 - 1/Pstar a) * A ≤ D := by
  let : Nonempty X := Nonempty.map (fun x : S => x.val) inferInstance
  rw [trace_gram] at htrace
  have hin (m : ℕ) (x : S) (y : X) : 0 ≤ joint S (power μ m) x y :=
    mul_nonneg (by positivity) ((row_law (power_law hμ m) x.val).1 y)
  have hA := (Real.log_nonneg (show 1 ≤ (Fintype.card X : ℝ) by
    exact_mod_cast Fintype.card_pos (α := X))).trans ha
  apply finish hA hp hb hl
  intro hd
  have h := WalkList.iterate (fun m => joint S (power μ m)) hin
    (fun m => joint_row S (power_law hμ m)) (joint_start (G := G) S).ge
    (fun m => joint_step S μ (power μ m))
    (fun x => (row_law hμ x).1) (fun x => (row_law hμ x).2) htrace hD
    (r := 36) (a := a)
    (fun m hm => (hc m hm).trans (success_lower S hsym (power_law hμ (m+1))))
    (by simpa using sub_nonneg.mpr hd.le)
  rw [Fintype.card_coe] at h
  push_cast at h
  unfold Pstar
  linarith only [ha,h]

/-- Logarithms of the full and restricted tuple counts in the entropy bound. -/
theorem card_bounds {n F t : ℕ}
    (hL : 1000000 ≤ log (n : ℝ)) (ht : 1 ≤ t) (htF : 2 * t ≤ F) (hFn : F ≤ n)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ)) :
    log (n.descFactorial t : ℝ) ≤ t * log (n : ℝ) ∧
    499998 / 1000000 * (t * log (n : ℝ)) ≤ log (F.descFactorial t : ℝ) ∧
    36 * log 3 ≤ 0.00005 * (t * log (n : ℝ)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hFp : 0 < (F : ℝ) := by exact_mod_cast (show 0 < F by omega)
  have htp : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  refine ⟨?_, ?_, ?_⟩
  · have hp : 0 < (n.descFactorial t : ℝ) := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show t ≤ n by omega))
    have hmax : (n.descFactorial t : ℝ) ≤ (n : ℝ) ^ t := by
      exact_mod_cast Nat.descFactorial_le_pow n t
    simpa only [log_pow] using log_le_log hp hmax
  · have hhalf : 0 < (F : ℝ) / 2 := half_pos hFp
    have hmin : (F : ℝ) / 2 ≤ ((F + 1 - t : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show F ≤ (F + 1 - t) * 2 by omega)
    have hpow : ((F : ℝ) / 2) ^ t ≤ (F.descFactorial t : ℝ) := by
      refine (pow_le_pow_left₀ hhalf.le hmin t).trans ?_
      exact_mod_cast Nat.pow_sub_le_descFactorial F t
    have hlog := log_le_log (pow_pos hhalf t) hpow
    rw [log_pow, log_div hFp.ne' (by norm_num)] at hlog
    have hs := log_le_log (rpow_pos_of_pos hn _) hF
    rw [log_rpow hn] at hs
    have hletter : 499998 / 1000000 * log (n : ℝ) ≤ log (F : ℝ) - log 2 := by
      linarith only [hs, hL, Real.log_two_lt_d9]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hletter (Nat.cast_nonneg _)).trans hlog
  · have hA := mul_le_mul_of_nonneg_right htp (show 0 ≤ log (n : ℝ) by linarith)
    linarith only [hA, hL, Real.log_three_lt_d9]

/-- At the tuple levels used here the falling factorial loses at most
a factor of two per letter. -/
theorem two_mul_le_of_level {n F t : ℕ}
    (hL : 1000000 ≤ log (n : ℝ))
    (ht : (t : ℝ) ≤ (n : ℝ) ^ (13 / 100 : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ)) : 2 * t ≤ F := by
  have hn : 0 < (n : ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    rw [hz, log_zero] at hL
    norm_num at hL
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow : 2 * (n : ℝ) ^ (13 / 100 : ℝ) ≤ (n : ℝ) ^ (499999 / 1000000 : ℝ) := by
    rw [← log_le_log_iff (mul_pos h2 (rpow_pos_of_pos hn _)) (rpow_pos_of_pos hn _),
      log_mul h2.ne' (rpow_pos_of_pos hn _).ne', log_rpow hn, log_rpow hn]
    linarith only [hL, Real.log_two_lt_d9]
  exact_mod_cast (mul_le_mul_of_nonneg_left ht h2.le).trans (hpow.trans hF)


/-- The entropy list bound (2824–2830) at level t, with an explicit large-n
threshold. The action may in particular be the diagonal permutation action. -/
theorem tuple_list {n t : ℕ} [MulAction G (Fin t ↪ Fin n)] {F : Finset (Fin n)}
    (hL : 1000000 ≤ log (n : ℝ)) (ht : 1 ≤ t)
    (htn : (t : ℝ) ≤ (n : ℝ) ^ (13 / 100 : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    {B : Finset G} (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    (htrace : fixedTrace (Fin t ↪ Fin n) (gram μ) ≤ 3/2)
    {a : ℝ} (hc : ∀ m : ℕ, m < 36 →
      1 - ((m:ℝ)+1)*a ≤ retained B (power μ (m+1)))
    (hp : 15 ≤ Pstar a)
    {D : ℝ} (hD : ∀ y, ((images (starts F t) B y).card : ℝ) ≤ exp D) :
    0.49999 * (1 - 1/Pstar a) * (t * log (n:ℝ)) ≤ D := by
  have htf := two_mul_le_of_level hL htn hF
  have hfn : F.card ≤ n := by simpa using card_le_univ F
  obtain ⟨ha,hb,hl⟩ := card_bounds hL ht htf hfn hF
  have hs : (starts F t).card = F.card.descFactorial t := WalkCard.card_tuples_in F t
  have : Nonempty (starts F t) := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe, hs]
    exact Nat.descFactorial_pos.mpr (by omega)
  refine action_list (starts F t) hsym hμ htrace hc hp ?_ ?_ hl hD
  · simpa only [Fintype.card_embedding_eq, Fintype.card_fin] using ha
  · rw [hs]; norm_num at hb ⊢; linarith

end Six.WalkThirtySix
end
end

section
/- Six/WalkIntegral.lean -/
/-!
# From lists of tuples to many words

We write x for log (r/R') and E x for the log volume at R' exp x.  Thus
integration in dx is the paper's integration in dr/r.  The error terms below
are finite, uniform errors, so no interchange of asymptotic estimates and
integration is needed.  See paper.tex, lines 1797–1818 and 1837–1859.
-/

open Real MeasureTheory Set
open scoped BigOperators

namespace Six.WalkIntegral

/-- Cancelling translated intervals leaves the upper interval. The discarded
lower interval is nonnegative. This also applies to the terms in lines 2325–2330. -/
theorem cancel_upper {E : ℝ → ℝ} (hmono : Monotone E) (hn : ∀ x, 0 ≤ E x)
    {u v : ℝ} (huv : u ≤ v) (s : ℝ) :
    (∫ x in s..0, E (x + v) - E (x + u)) ≤ ∫ x in u..v, E x := by
  have hi (z : ℝ) : IntervalIntegrable (fun x => E (x + z)) volume s 0 :=
    Monotone.intervalIntegrable (fun _ _ h => hmono (add_le_add_left h _))
  rw [intervalIntegral.integral_sub (hi v) (hi u),
    intervalIntegral.integral_comp_add_right E, intervalIntegral.integral_comp_add_right E,
    zero_add, zero_add,
    intervalIntegral.integral_interval_sub_interval_comm' hmono.intervalIntegrable
      hmono.intervalIntegrable hmono.intervalIntegrable]
  exact sub_le_self _ (intervalIntegral.integral_nonneg_of_forall (by linarith) hn)

/-- Equation in lines 1849–1852. Here u, v and H are the logarithms of the
three scale factors, and s is the logarithm of the lower cutoff relative to R'. -/
theorem cancel {E : ℝ → ℝ} (hmono : Monotone E) (hn : ∀ x, 0 ≤ E x)
    {u v H : ℝ} (huv : u ≤ v) (hv : v ≤ H) (s : ℝ) :
    (∫ x in s..0, E (x + v) - E (x + u)) ≤ (v - u) * E H := by
  refine (cancel_upper hmono hn huv s).trans ?_
  have hc : IntervalIntegrable (fun _ => E H) volume u v := intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on huv hmono.intervalIntegrable hc
    (fun _ hx => hmono (hx.2.trans hv))
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

/-- A finite family of stabiliser and reading inequalities.  The auxiliary
list and centraliser terms need not be measurable.  Only monotonicity and
nonnegativity of log volume are used in the integration. -/
theorem ahead {n : ℕ} {E D : ℝ → ℝ} {C : Fin n → ℝ → ℝ}
    {u v : Fin n → ℝ} {h H p a δ ε ζ : ℝ}
    (hmono : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hh : 0 ≤ h) (hhH : h ≤ H) (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ H)
    (ha : 0 < a)
    (hlist : ∀ x ∈ Icc (-100 : ℝ) 0, p * exp (a * x) - δ ≤ D x)
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0,
      n * D x ≤ E (x + h) - E x + ∑ i, C i x + ε)
    (hread : ∀ i, ∀ x ∈ Icc (-100 : ℝ) 0, C i x ≤ E (x + v i) - E (x + u i) + ζ) :
    n * p * (1 - exp (-100 * a)) / a ≤
      (h + ∑ i, (v i - u i)) * E H + 100 * (ε + n * (ζ + δ)) := by
  let B : ℝ := ε + n * (ζ + δ)
  let g : Fin n → ℝ → ℝ := fun i x => E (x + v i) - E (x + u i)
  have hi (z : ℝ) : IntervalIntegrable (fun x => E (x + z)) volume (-100) 0 :=
    Monotone.intervalIntegrable (fun _ _ hxy => hmono (add_le_add_left hxy _))
  have hg (i : Fin n) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (g i) volume (-100) 0 := (hi _).sub (hi _)
  have hs : IntervalIntegrable (fun x => ∑ i, g i x) volume (-100) 0 := by
    rw [show (fun x => ∑ i, g i x) = ∑ i, g i by funext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ hg
  have h₀ := (hi h).sub (hi 0)
  have hB : IntervalIntegrable (fun _ => B) volume (-100) 0 := intervalIntegrable_const
  have hl : IntervalIntegrable (fun x => (n : ℝ) * p * exp (a * x)) volume (-100) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hcompare := intervalIntegral.integral_mono_on (by norm_num : (-100 : ℝ) ≤ 0) hl
    ((h₀.add hs).add hB) (by
      intro x hx
      have hsum : ∑ i, C i x ≤ ∑ i, (g i x + ζ) :=
        Finset.sum_le_sum fun i _ => hread i x hx
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      dsimp only [B]
      rw [add_zero]
      linarith only [hsum, hstab x hx, mul_le_mul_of_nonneg_left (hlist x hx)
        (Nat.cast_nonneg (α := ℝ) n)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp ha.ne',
    integral_exp, mul_zero, exp_zero, smul_eq_mul,
    intervalIntegral.integral_add (h₀.add hs) hB, intervalIntegral.integral_add h₀ hs,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum hg] at hcompare
  have hsum : ∑ i, (∫ x in (-100 : ℝ)..0, g i x) ≤ ∑ i, (v i - u i) * E H :=
    Finset.sum_le_sum fun i _ => cancel hmono hn (huv i) (hv i) _
  rw [← Finset.sum_mul] at hsum
  have hfirst := cancel hmono hn hh hhH (-100)
  rw [sub_zero] at hfirst
  rw [show a * (-100) = -100 * a by ring] at hcompare
  dsimp only [B] at hcompare
  rw [div_eq_mul_inv]
  linarith only [hcompare, hsum, hfirst]




/-- The stabiliser radii from line 1839, in units of the varying radius. -/
noncomputable def A (i : ℕ) : ℝ := 4.86 * 1.415 ^ i - 2.445

theorem radius_gap (i : ℕ) : 1.415 * A i + 0.001 ≤ A (i + 1) - 1 := by
  unfold A
  rw [pow_succ]
  linarith

private theorem scales (i : Fin 4) :
    0 < A i ∧ 4.246 * A i ≤ 49 := by
  fin_cases i <;> norm_num [A]

private theorem cost_log : log (A 4) + 4 * log 4.246 ≤ 8.64 := by
  have he : (2.718 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h₁ : log (A 4) ≤ 2.84 := by
    apply (log_le_iff_le_exp (by norm_num [A] : 0 < A 4)).2
    rw [show (2.84 : ℝ) = 1 + 1 + 0.84 by norm_num, exp_add, exp_add]
    refine le_trans ?_ (mul_le_mul (mul_le_mul he he (by norm_num) (exp_pos _).le)
      (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.84) 5)
      (by positivity) (by positivity))
    norm_num [A, Finset.sum_range_succ, Nat.factorial]
  have h₂ : log 4.246 ≤ 1.45 := by
    apply (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 4.246)).2
    rw [show (1.45 : ℝ) = 1 + 0.45 by norm_num, exp_add]
    refine le_trans ?_ (mul_le_mul he
      (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.45) 4)
      (by positivity) (by positivity))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private theorem exp_eight : 6.4 * 9 * 49 ≤ exp 8 := by
  rw [show (8 : ℝ) = ↑(8 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283)
    exp_one_gt_d9.le 8)

private theorem supply_coeff :
    11.768 ≤ 4 * 0.447 * exp (-0.08 * log (6.4 * 9 * 49)) * (1 - exp (-8)) / 0.08 := by
  have h₁ : 0.5268 ≤ exp (-0.08 * log (6.4 * 9 * 49)) := by
    have hlog := (log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6.4 * 9 * 49)).2 exp_eight
    refine le_trans (b := exp (-1 + 0.36)) ?_ (exp_le_exp.2 (by linarith))
    rw [exp_add]
    refine le_trans ?_ (mul_le_mul exp_neg_one_gt_d9.le
      (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.36) 4)
      (by positivity) (exp_pos _).le)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h₂ : 0.9996 ≤ 1 - exp (-8) := by
    rw [exp_neg]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6.4 * 9 * 49) exp_eight
    rw [one_div, one_div] at h
    linarith
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.08)).2
  linarith only [mul_le_mul h₁ h₂ (by norm_num) (exp_pos _).le]

/-- The four-step word supply bound, lines 1844–1859, with an explicit
error budget. In the application T is tⱼ L. The lower bound on D combines
the past power estimate (1805) and the entropy estimate (1817). -/
theorem ahead_four {E D : ℝ → ℝ} {C : Fin 4 → ℝ → ℝ}
    {T δ ε ζ : ℝ} (hmono : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hT : 0 < T) (herr : ε + 4 * (ζ + δ) ≤ 0.0001 * T)
    (hlist : ∀ x ∈ Icc (-100 : ℝ) 0,
      0.447 * T * exp (0.08 * (x - log (6.4 * 9 * 49))) - δ ≤ D x)
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0,
      4 * D x ≤ E (x + log (A 4)) - E x + ∑ i, C i x + ε)
    (hread : ∀ i, ∀ x ∈ Icc (-100 : ℝ) 0,
      C i x ≤ E (x + log (4.246 * A i)) - E (x + log (A i)) + ζ) :
    1.36 * T < E (log 49) := by
  have hu (i : Fin 4) : log (A i) ≤ log (4.246 * A i) := by
    have hi := (scales i).1
    exact log_le_log hi (by linarith)
  have hv (i : Fin 4) : log (4.246 * A i) ≤ log 49 := by
    have hi := (scales i).1
    exact log_le_log (by positivity) (scales i).2
  have h := ahead (n := 4) (h := log (A 4)) (H := log 49)
    (u := fun i => log (A i)) (v := fun i => log (4.246 * A i))
    (a := 0.08) (p := 0.447 * T * exp (-0.08 * log (6.4 * 9 * 49))) (δ := δ)
    (C := C) (D := D) (ε := ε) (ζ := ζ) hmono hn
    (log_nonneg (by norm_num [A])) (log_le_log (by norm_num [A]) (by norm_num [A]))
    hu hv (by norm_num) (by
      intro x hx
      refine le_trans (le_of_eq ?_) (hlist x hx)
      rw [mul_assoc (0.447 * T), ← exp_add,
        show -0.08 * log (6.4 * 9 * 49) + 0.08 * x =
          0.08 * (x - log (6.4 * 9 * 49)) by ring])
    (by simpa only [Nat.cast_ofNat] using hstab) hread
  have hdiff (i : Fin 4) : log (4.246 * A i) - log (A i) = log 4.246 := by
    rw [log_mul (by norm_num) (scales i).1.ne', add_sub_cancel_right]
  simp only [hdiff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, show (-100 : ℝ) * 0.08 = -8 by norm_num] at h
  have hc := (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.08)).1 supply_coeff
  have hb := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.08)).1 h
  linarith only [hb, mul_le_mul_of_nonneg_right hc hT.le,
    mul_le_mul_of_nonneg_right cost_log (hn (log 49)), herr, hT]

end Six.WalkIntegral
end

section
/- Six/WalkSigned.lean -/
/-!
# The six signed intervals

For paper.tex lines 2310–2344, 2599–2608, 2830–2835 and 3246. We prove
the bound 6.652 by regrouping endpoints, avoiding a search over thresholds.
Write a,b,d,e,k for Aᵢ, cᵢ Aᵢ, 2.46 Aᵢ, 2.46 cᵢ Aᵢ, kᵢ Aᵢ respectively.
The interval from 1 to a₀ pays for the reversed intervals from d₀ to a₁,
d₁ to a₂ and b₀ to a₃. The interval from b₀ to a₄ pays for the remaining
reversal from b₂ to k₁. All thirteen other pairs are increasing.
-/

open Real MeasureTheory Set Six.WalkIntegral
open scoped BigOperators

namespace Six.WalkSigned
noncomputable section

def c (i : ℕ) : ℝ := if i < 3 then 5.5 else if i = 3 then 4 else if i = 4 then 2.65 else 1.8

/-- Round the long radius upwards. -/
def K (i : ℕ) : ℝ :=
  if i < 3 then 8.6083 else if i = 3 then 6.5073 else if i = 4 then 4.639 else 3.4899

def b (i : ℕ) : ℝ := c i * A i
def d (i : ℕ) : ℝ := 2.46 * A i
def e (i : ℕ) : ℝ := 2.46 * b i
def k (i : ℕ) : ℝ := K i * A i

theorem radii (i : ℕ) (hi : i < 6) :
    0 < A i ∧ 1 ≤ c i ∧ c i ≤ K i ∧ 1.42 * √(1 + c i + c i ^ 2) ≤ K i := by
  have hs : 1.42 ^ 2 * (1 + c i + c i ^ 2) ≤ K i ^ 2 := by
    interval_cases i <;> norm_num [c, K]
  have hp : 0 < A i ∧ 1 ≤ c i ∧ c i ≤ K i := by
    interval_cases i <;> norm_num [c, K, A]
  refine ⟨hp.1, hp.2.1, hp.2.2, ?_⟩
  apply le_of_sq_le_sq _ (by linarith [hp.2.1, hp.2.2])
  rw [mul_pow, Real.sq_sqrt (by nlinarith [hp.2.1])]
  exact hs

/-- The primitive is evaluated at a ratio of radii. -/
def W (E : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..log x, E t

def G (E : ℝ → ℝ) (x : ℝ) := W E x - log x * E (log 112)

def total (F : ℝ → ℝ) : ℝ :=
  F (A 6) - F 1 + ∑ i ∈ Finset.range 6,
    (F (k i) - F (b i) + (F (e i) - F (d i)) - (F (b i) - F (A i)))

theorem W_sub {E : ℝ → ℝ} (hm : Monotone E) (y x : ℝ) :
    W E y - W E x = ∫ t in log x..log y, E t :=
  intervalIntegral.integral_interval_sub_left hm.intervalIntegrable hm.intervalIntegrable

private theorem above {E : ℝ → ℝ} (hm : Monotone E) {x y z : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) :
    G E y - G E x ≤ (log y - log x) * (E (log z) - E (log 112)) := by
  have h := intervalIntegral.integral_mono_on (log_le_log hx hxy) hm.intervalIntegrable
    (show IntervalIntegrable (fun _ => E (log z)) volume (log x) (log y)
      from intervalIntegrable_const) (fun _ ht => hm (ht.2.trans (log_le_log (hx.trans_le hxy) hyz)))
  rw [← W_sub hm, intervalIntegral.integral_const, smul_eq_mul] at h
  unfold G
  linarith only [h]

private theorem below {E : ℝ → ℝ} (hm : Monotone E) {x y z : ℝ}
    (hz : 0 < z) (hzx : z ≤ x) (hxy : x ≤ y) :
    (log y - log x) * (E (log z) - E (log 112)) ≤ G E y - G E x := by
  have h := intervalIntegral.integral_mono_on (log_le_log (hz.trans_le hzx) hxy)
    (show IntervalIntegrable (fun _ => E (log z)) volume (log x) (log y)
      from intervalIntegrable_const) hm.intervalIntegrable
    (fun _ ht => hm ((log_le_log hz hzx).trans ht.1))
  rw [← W_sub hm, intervalIntegral.integral_const, smul_eq_mul] at h
  unfold G
  linarith only [h]

private theorem down {E : ℝ → ℝ} (hm : Monotone E) (x y : ℝ)
    (h : 0 < x ∧ x ≤ y ∧ y ≤ 112) : G E y ≤ G E x := by
  simpa only [sub_self, mul_zero, sub_nonpos] using above hm h.1 h.2.1 h.2.2

private theorem first_group {E : ℝ → ℝ} (hm : Monotone E) :
    G E (A 0) - G E 1 ≤ G E (d 0) - G E (A 1) +
      (G E (d 1) - G E (A 2)) + (G E (b 0) - G E (A 3)) := by
  have h : log (d 0 / A 1 * (d 1 / A 2) * (b 0 / A 3)) ≤ log (A 0) :=
    log_le_log (by norm_num [d, b, A, c]) (by norm_num [d, b, A, c])
  rw [log_mul (by norm_num [d, A]) (by norm_num [b, c, A]),
    log_mul (by norm_num [d, A]) (by norm_num [d, A]),
    log_div (by norm_num [d, A]) (by norm_num [A]),
    log_div (by norm_num [d, A]) (by norm_num [A]),
    log_div (by norm_num [b, c, A]) (by norm_num [A])] at h
  have ha := above hm (x := 1) (y := A 0) (z := A 0) (by norm_num)
    (by norm_num [A]) le_rfl
  rw [log_one] at ha
  have h₀ := below hm (x := A 1) (y := d 0) (z := A 0)
    (by norm_num [A]) (by norm_num [A]) (by norm_num [d, A])
  have h₁ := below hm (x := A 2) (y := d 1) (z := A 0)
    (by norm_num [A]) (by norm_num [A]) (by norm_num [d, A])
  have h₂ := below hm (x := A 3) (y := b 0) (z := A 0)
    (by norm_num [A]) (by norm_num [A]) (by norm_num [b, A, c])
  have hq := mul_le_mul_of_nonpos_right h (sub_nonpos.mpr
    (hm (log_le_log (by norm_num [A] : 0 < A 0) (by norm_num [A] : A 0 ≤ 112))))
  linarith only [ha, h₀, h₁, h₂, hq]

private theorem second_group {E : ℝ → ℝ} (hm : Monotone E) :
    G E (A 4) - G E (b 0) ≤ G E (b 2) - G E (k 1) := by
  have h : log (b 2 / k 1) ≤ log (A 4 / b 0) :=
    log_le_log (by norm_num [b, c, k, K, A]) (by norm_num [b, c, k, K, A])
  rw [log_div (by norm_num [b, c, A]) (by norm_num [k, K, A]),
    log_div (by norm_num [A]) (by norm_num [b, c, A])] at h
  have ha := above hm (x := b 0) (y := A 4) (z := A 4) (by norm_num [b, c, A])
    (by norm_num [b, c, A]) le_rfl
  have hb := below hm (x := k 1) (y := b 2) (z := A 4)
    (by norm_num [A]) (by norm_num [k, K, A]) (by norm_num [k, K, b, c, A])
  have hq := mul_le_mul_of_nonpos_right h (sub_nonpos.mpr
    (hm (log_le_log (by norm_num [A] : 0 < A 4) (by norm_num [A] : A 4 ≤ 112))))
  linarith only [ha, hb, hq]

private theorem total_G {E : ℝ → ℝ} (hm : Monotone E) : total (G E) ≤ 0 := by
  unfold total
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linarith only [first_group hm, second_group hm,
    down hm (d 2) (k 0) (by norm_num [d, k, K, A]),
    down hm (b 1) (A 5) (by norm_num [b, c, A]),
    down hm (b 1) (e 0) (by norm_num [b, e, c, A]),
    down hm (d 3) (A 6) (by norm_num [d, A]),
    down hm (b 2) (e 1) (by norm_num [b, e, c, A]),
    down hm (d 4) (k 3) (by norm_num [d, k, K, A]),
    down hm (b 3) (e 2) (by norm_num [b, e, c, A]),
    down hm (b 3) (e 3) (by norm_num [b, e, c, A]),
    down hm (b 4) (k 4) (by norm_num [b, c, k, K, A]),
    down hm (b 4) (e 4) (by norm_num [b, e, c, A]),
    down hm (b 5) (k 5) (by norm_num [b, c, k, K, A]),
    down hm (b 5) (e 5) (by norm_num [b, e, c, A]),
    down hm (d 5) (k 2) (by norm_num [d, k, K, A])]


private theorem total_log : total log ≤ 6.652 := by
  have hu (i : ℕ) (hi : i ∈ Finset.range 6) : 0 < K i / c i := by
    obtain ⟨_, hc, hk, _⟩ := radii i (Finset.mem_range.mp hi)
    exact div_pos (by linarith) (by linarith)
  have hp : 0 < ∏ i ∈ Finset.range 6, K i / c i := Finset.prod_pos hu
  have h : total log = log (A 6 * ∏ i ∈ Finset.range 6, K i / c i) := by
    unfold total
    rw [log_mul (by norm_num [A]) hp.ne', log_one, sub_zero,
      log_prod (fun i hi => (hu i hi).ne')]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨ha, hc, hk, _⟩ := radii i (Finset.mem_range.mp hi)
    have hcp : 0 < c i := by linarith
    have hkp : 0 < K i := by linarith
    unfold b d e k b
    rw [log_mul hkp.ne' ha.ne', log_mul hcp.ne' ha.ne',
      log_mul (by norm_num) (mul_pos hcp ha).ne',
      log_mul hcp.ne' ha.ne', log_mul (by norm_num) ha.ne',
      log_div hkp.ne' hcp.ne']
    ring
  rw [h]
  apply (log_le_iff_le_exp (mul_pos (by norm_num [A]) hp)).2
  rw [show (6.652 : ℝ) = ↑(6 : ℕ) * (1 : ℝ) + 0.652 by norm_num, exp_add, exp_nat_mul]
  refine le_trans ?_ (mul_le_mul
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) exp_one_gt_d9.le 6)
    (sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.652) 6) (by positivity) (by positivity))
  norm_num [A, K, c, Finset.prod_range_succ, Finset.sum_range_succ, Nat.factorial]

/-- The numerical estimate in lines 2333–2337 holds for every nonnegative
increasing function, with the radii rounded upwards as in `radii`. -/
theorem signed {E : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x) :
    total (W E) ≤ 6.652 * E (log 112) := by
  have hid : total (G E) = total (W E) - total log * E (log 112) := by
    unfold total G
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  exact le_trans (sub_nonpos.mp (hid ▸ total_G hm : total (W E) - total log * E (log 112) ≤ 0))
    (mul_le_mul_of_nonneg_right total_log (hn _))


private theorem shift {E : ℝ → ℝ} (hm : Monotone E) (z u v : ℝ) :
    IntervalIntegrable (fun x => E (x + z)) volume u v :=
  Monotone.intervalIntegrable (fun _ _ hxy => hm (add_le_add_left hxy _))

/-- Use the coset reading estimate over the whole range and the short
reading estimate only over its upper end. The second integral is signed,
as in the two-line estimate of paper.tex, lines 2326–2330. -/
theorem coset {E C : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hmc : Monotone C) (hnc : ∀ x, 0 ≤ C x)
    {u v w m ζ θ : ℝ} (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (hmul : 0 < m)
    (hread : ∀ x ∈ Icc (-100 : ℝ) 0, 2 * C (x + log u) ≤
      C (x + log v) + (E (x + log w) - E (x + log v)) + ζ)
    (hshort : ∀ x ∈ Icc (log u) (log v), C x ≤ E (x + log m) - E x + θ) :
    (∫ x in (-100 : ℝ)..0, C (x + log u)) ≤
      W E w - W E v + (W E (m * v) - W E (m * u)) - (W E v - W E u)
       + 100 * ζ + (log v - log u) * θ := by
  have hv := hu.trans_le huv
  have hu' := log_le_log hu huv
  have hv' := log_le_log hv hvw
  have hcu := shift hmc (log u) (-100) 0
  have hcv := shift hmc (log v) (-100) 0
  have he := (shift hm (log w) (-100) 0).sub (shift hm (log v) (-100) 0)
  have hz : IntervalIntegrable (fun _ => ζ) volume (-100) 0 := intervalIntegrable_const
  have hlong := intervalIntegral.integral_mono_on (by norm_num : (-100 : ℝ) ≤ 0)
    (hcu.const_mul 2) ((hcv.add he).add hz) hread
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hcv.add he) hz,
    intervalIntegral.integral_add hcv he, intervalIntegral.integral_const, smul_eq_mul] at hlong
  have hdiff := cancel_upper hmc hnc hu' (-100)
  rw [intervalIntegral.integral_sub hcv hcu] at hdiff
  have hinter := cancel_upper hm hn hv' (-100)
  rw [← W_sub hm] at hinter
  have hen : IntervalIntegrable E volume (log u) (log v) := hm.intervalIntegrable
  have ht : IntervalIntegrable (fun _ => θ) volume (log u) (log v) := intervalIntegrable_const
  have hem := shift hm (log m) (log u) (log v)
  have htop := intervalIntegral.integral_mono_on hu' hmc.intervalIntegrable
    ((hem.sub hen).add ht) hshort
  rw [intervalIntegral.integral_add (hem.sub hen) ht, intervalIntegral.integral_sub hem hen,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_comp_add_right,
    add_comm (log u), add_comm (log v), ← log_mul hmul.ne' hu.ne',
    ← log_mul hmul.ne' hv.ne', ← W_sub hm, ← W_sub hm] at htop
  linarith only [hlong, hdiff, hinter, htop]


/-- The exact long radius in line 2319, in units of the varying r. -/
def long (i : ℕ) : ℝ := 1.42 * √(1 + c i + c i ^ 2) * A i

set_option maxHeartbeats 180000 in
private theorem at_scale {E C : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hmc : Monotone C) (hnc : ∀ x, 0 ≤ C x) {ζ θ : ℝ} (hθ : 0 ≤ θ)
    {i : ℕ} (hi : i < 6)
    (hread : ∀ x ∈ Icc (-100 : ℝ) 0, 2 * C (x + log (A i)) ≤
      C (x + log (b i)) + (E (x + log (long i)) - E (x + log (b i))) + ζ)
    (hshort : ∀ x ∈ Icc (log (A i)) (log (b i)), C x ≤ E (x + log 2.46) - E x + θ) :
    (∫ x in (-100 : ℝ)..0, C (x + log (A i))) ≤
      W E (k i) - W E (b i) + (W E (e i) - W E (d i)) - (W E (b i) - W E (A i))
       + (100 * ζ + 2 * θ) := by
  obtain ⟨ha, hc, hk, hs⟩ := radii i hi
  have hab : A i ≤ b i := by unfold b; exact le_mul_of_one_le_left ha.le hc
  have hbk : b i ≤ k i := by unfold b k; exact mul_le_mul_of_nonneg_right hk ha.le
  have hlong : log (long i) ≤ log (k i) := by
    unfold long k
    have hc' := zero_lt_one.trans_le hc
    exact log_le_log (by positivity) (mul_le_mul_of_nonneg_right hs ha.le)
  have hl : log (b i) - log (A i) ≤ 2 := by
    rw [b, log_mul (zero_lt_one.trans_le hc).ne' ha.ne', add_sub_cancel_right]
    apply (log_le_iff_le_exp (zero_lt_one.trans_le hc)).2
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by norm_num) exp_one_gt_d9.le)
    unfold c; split_ifs <;> norm_num
  have h := coset hm hn hmc hnc ha hab hbk (by norm_num : (0 : ℝ) < 2.46)
    (u := A i) (v := b i) (w := k i) (ζ := ζ) (θ := θ) (by
      intro x hx
      refine le_trans (hread x hx) ?_
      have hx' : E (x + log (long i)) ≤ E (x + log (k i)) := hm (by linarith only [hlong])
      linarith only [hx']) hshort
  unfold d e
  linarith only [h, mul_le_mul_of_nonneg_right hl hθ]

/-- Word supply from six scales, retaining the exponent and the normalisation
in the list bound as parameters. In lines 2830–2835 one takes
p = .447 (tⱼ L) exp(−a log(3.05 · 112 Dⱼ √dⱼ)). This estimate is retained in
the last section at line 3246. -/
theorem ahead_six {E C D : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hmc : Monotone C) (hnc : ∀ x, 0 ≤ C x)
    {p a δ ε ζ θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ)
    (hlist : ∀ x ∈ Icc (-100 : ℝ) 0, p * exp (a * x) - δ ≤ D x)
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0, 6 * D x ≤
      E (x + log (A 6)) - E x + ∑ i ∈ Finset.range 6, C (x + log (A i)) + ε)
    (hread : ∀ i < 6, ∀ x ∈ Icc (-100 : ℝ) 0, 2 * C (x + log (A i)) ≤
      C (x + log (b i)) + (E (x + log (long i)) - E (x + log (b i))) + ζ)
    (hshort : ∀ i < 6, ∀ x ∈ Icc (log (A i)) (log (b i)),
      C x ≤ E (x + log 2.46) - E x + θ) :
    6 * p * (1 - exp (-100 * a)) / a ≤
      6.652 * E (log 112) + 100 * (ε + 6 * (ζ + δ)) + 12 * θ := by
  let g : ℕ → ℝ → ℝ := fun i x => C (x + log (A i))
  have hg (i : ℕ) (_ : i ∈ Finset.range 6) : IntervalIntegrable (g i) volume (-100) 0 :=
    shift hmc _ _ _
  have hs : IntervalIntegrable (fun x => ∑ i ∈ Finset.range 6, g i x) volume (-100) 0 := by
    rw [show (fun x => ∑ i ∈ Finset.range 6, g i x) = ∑ i ∈ Finset.range 6, g i by
          funext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum (Finset.range 6) hg
  have he := (shift hm (log (A 6)) (-100) 0).sub (shift hm (log 1) (-100) 0)
  have hB : IntervalIntegrable (fun _ => ε + 6 * δ) volume (-100) 0 := intervalIntegrable_const
  have hl : IntervalIntegrable (fun x => 6 * p * exp (a * x)) volume (-100) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hcompare := intervalIntegral.integral_mono_on (by norm_num : (-100 : ℝ) ≤ 0) hl
    ((he.add hs).add hB) (by
      intro x hx
      dsimp only [g]
      rw [log_one, add_zero]
      linarith only [hstab x hx, hlist x hx])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp ha.ne',
    integral_exp, mul_zero, exp_zero, smul_eq_mul,
    intervalIntegral.integral_add (he.add hs) hB, intervalIntegral.integral_add he hs,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_finsetSum hg,
    show a * (-100) = -100 * a by ring] at hcompare
  have hstart := cancel_upper hm hn
    (log_le_log (by norm_num : (0 : ℝ) < 1) (by norm_num [A] : 1 ≤ A 6)) (-100)
  rw [← W_sub hm] at hstart
  have hsum := Finset.sum_le_sum (s := Finset.range 6) (fun i hi =>
    at_scale hm hn hmc hnc hθ (Finset.mem_range.mp hi) (hread i (Finset.mem_range.mp hi))
      (hshort i (Finset.mem_range.mp hi)))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  have hbound := signed hm hn
  unfold total at hbound
  dsimp only [g] at hcompare
  rw [div_eq_mul_inv]
  linarith only [hcompare, hstart, hsum, hbound]

end
end Six.WalkSigned
end

section
/- Six/WalkVolume.lean -/
/-!
# Volume in the last four blocks

In paper.tex, lines 2742–2750, 2781–2784, 2828–2835 and 3244–3246, the four
values of the required volume are uniform within each block. All estimates
below use exact rational inequalities, with lower Taylor bounds for exp.
-/

open Real Set Six.WalkSigned

namespace Six.WalkVolume
noncomputable section

def factor (i : Fin 4) : ℝ := 3.05 * 112 * BlockNext.D i * √(BlockNext.d i : ℝ)
def margin : Fin 4 → ℝ := ![1.452, 1.170, 1.146, 1.127]

theorem factor_pos (i : Fin 4) : 0 < factor i := by
  have h := BlockNext.D_pos i
  have hd := BlockNext.d_pos i
  unfold factor
  positivity

theorem exponent_pos (i : Fin 4) : 0 < BlockNext.a i := by
  fin_cases i <;> norm_num [BlockNext.a]

private def poly (x : ℝ) := ∑ j ∈ Finset.range 8, x ^ j / (Nat.factorial j : ℝ)

private theorem poly_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly x := by
  unfold poly
  positivity

private theorem poly_exp {x : ℝ} (hx : 0 ≤ x) : poly x ≤ exp x :=
  sum_le_exp_of_nonneg hx 8

private theorem estimate {F a q r : ℝ} (n m : ℕ)
    (hF : 0 < F) (ha : 0 < a) (hr : 0 ≤ r)
    (hs : F ^ 2 ≤ ((2.7182818283 : ℝ) ^ n * poly r) ^ 2)
    (hm : (m : ℝ) ≤ 100 * a)
    (hz : 0 ≤ 2 - a * (n + r))
    (hnum : 6.652 * a * q <
      6 * 0.447 * (0.36787944116 ^ 2 * poly (2 - a * (n + r))) *
        (1 - (2.7182818283 ^ m)⁻¹)) :
    6.652 * a * q < 6 * 0.447 * exp (-a * log F) * (1 - exp (-100 * a)) := by
  have hl : log F ≤ n + r := by
    apply (log_le_iff_le_exp hF).2
    rw [show (n : ℝ) + r = n * (1 : ℝ) + r by ring, exp_add, exp_nat_mul]
    refine le_trans (le_of_sq_le_sq hs (mul_nonneg (by positivity) (poly_nn hr))) ?_
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n)
      (poly_exp hr) (poly_nn hr) (by positivity)
  have h₁ : 0.36787944116 ^ 2 * poly (2 - a * (n + r)) ≤ exp (-a * log F) := by
    have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_neg_one_gt_d9.le 2)
      (poly_exp hz) (poly_nn hz) (by positivity)
    rw [← exp_nat_mul, ← exp_add] at h
    apply h.trans
    apply exp_le_exp.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hl ha.le]
  have h₂ : 1 - (2.7182818283 ^ m)⁻¹ ≤ 1 - exp (-100 * a) := by
    have h : (2.7182818283 : ℝ) ^ m ≤ exp (100 * a) := by
      apply (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le m).trans
      rw [← exp_nat_mul, mul_one]
      exact exp_le_exp.mpr hm
    rw [neg_mul, exp_neg]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) h |>
      (by simpa only [one_div] using ·)) _
  have hn : 0 ≤ 1 - (2.7182818283 ^ m : ℝ)⁻¹ := by
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  exact hnum.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    h₂ hn (by positivity))

private def whole : Fin 4 → ℕ := ![10, 10, 8, 8]
private def remLog : Fin 4 → ℝ := ![0.968, 0.2057, 0.889, 0.276]
private def decay : Fin 4 → ℕ := ![9, 11, 12, 12]

/-- Coefficients in the line immediately after the displayed formula at 2833. -/
theorem coefficient (i : Fin 4) :
    6.652 * BlockNext.a i * margin i <
      6 * 0.447 * exp (-BlockNext.a i * log (factor i)) * (1 - exp (-100 * BlockNext.a i)) := by
  apply estimate (r := remLog i) (whole i) (decay i) (factor_pos i) (exponent_pos i)
  · fin_cases i <;> norm_num [remLog]
  · rw [factor, mul_pow, sq_sqrt (by positivity)]
    fin_cases i <;> norm_num [BlockNext.D, BlockNext.d, whole, remLog, poly,
      Finset.sum_range_succ, Nat.factorial]
  · fin_cases i <;> norm_num [decay, BlockNext.a]
  · fin_cases i <;> norm_num [whole, remLog, BlockNext.a]
  · fin_cases i <;> norm_num [BlockNext.a, margin, decay, whole, remLog, poly,
      Finset.sum_range_succ, Nat.factorial]

theorem slack (i : Fin 4) : BlockNext.nu i + 0.0001 + 0.0008 ≤ margin i := by
  fin_cases i <;> norm_num [BlockNext.nu, margin]


/-- The volume bound (2782–2784) for every final block. T denotes tⱼ log n.
The error budget includes the errors in both readings and the entropy bound. -/
theorem volume (i : Fin 4) {E C D : ℝ → ℝ} (hm : Monotone E) (hn : ∀ x, 0 ≤ E x)
    (hmc : Monotone C) (hnc : ∀ x, 0 ≤ C x)
    {T δ ε ζ θ : ℝ} (hT : 0 < T) (hθ : 0 ≤ θ)
    (herr : 100 * (ε + 6 * (ζ + δ)) + 12 * θ ≤ 0.004 * T)
    (hlist : ∀ x ∈ Icc (-100 : ℝ) 0,
      0.447 * T * exp (BlockNext.a i * (x - log (factor i))) - δ ≤ D x)
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0, 6 * D x ≤
      E (x + log (WalkIntegral.A 6)) - E x +
        ∑ j ∈ Finset.range 6, C (x + log (WalkIntegral.A j)) + ε)
    (hread : ∀ j < 6, ∀ x ∈ Icc (-100 : ℝ) 0, 2 * C (x + log (WalkIntegral.A j)) ≤
      C (x + log (b j)) + (E (x + log (long j)) - E (x + log (b j))) + ζ)
    (hshort : ∀ j < 6, ∀ x ∈ Icc (log (WalkIntegral.A j)) (log (b j)),
      C x ≤ E (x + log 2.46) - E x + θ) :
    (BlockNext.nu i + 0.0001) * T ≤ E (log 112) := by
  have ha := exponent_pos i
  have h := ahead_six hm hn hmc hnc ha hθ (D := D) (δ := δ)
    (p := 0.447 * T * exp (-BlockNext.a i * log (factor i))) (by
      intro x hx
      refine le_trans (le_of_eq ?_) (hlist x hx)
      rw [mul_assoc (0.447 * T), ← exp_add,
        show -BlockNext.a i * log (factor i) + BlockNext.a i * x =
          BlockNext.a i * (x - log (factor i)) by ring]) hstab hread hshort
  have lower : 6.652 * margin i * T <
      6 * (0.447 * T * exp (-BlockNext.a i * log (factor i))) *
        (1 - exp (-100 * BlockNext.a i)) / BlockNext.a i := by
    apply (lt_div_iff₀ ha).2
    linarith only [mul_lt_mul_of_pos_right (coefficient i) hT]
  linarith only [lower.trans_le h, herr, mul_le_mul_of_nonneg_right (slack i) hT.le, hT]

end
end Six.WalkVolume
end

section
/- Six/WalkSupply.lean -/
/-! From past walks to the supply of words in a final power block.
See paper.tex lines 2808–2835 and 3244–3246. The hypotheses keep the
walk, its displacement cost, the grid price and the two reading estimates
separate. The output counts actual group elements in the required ball. -/

noncomputable section
namespace Six.WalkSupply

open Real Set Six.WalkCondition Six.WalkOrbit Six.WalkVolume
open Six.BlockGrid Six.BlockNext

/-- Radius at logarithmic coordinate x. -/
def radius (j : Fin 4) (s x : ℝ) : ℝ :=
  s / (112 * D j * √(d j : ℝ)) * exp x

theorem radius_pos (j : Fin 4) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < radius j s x := by
  have h := D_pos j
  have hk := d_pos j
  unfold radius
  positivity

theorem radius_end (j : Fin 4) (s : ℝ) :
    radius j s (log 112) = s / (D j * √(d j : ℝ)) := by
  rw [radius, exp_log (by norm_num)]
  field_simp

theorem radius_ratio (j : Fin 4) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (radius j s x / (3.05*s)) ^ a j = exp (a j * (x - log (factor j))) := by
  have hp := factor_pos j
  rw [show radius j s x / (3.05*s) = exp x / factor j by
        unfold radius factor; field_simp, rpow_def_of_pos (by positivity),
      log_div (exp_pos _).ne' hp.ne', log_exp, mul_comm]


variable {G : Type*} [Fintype G]

/-- Logarithmic volume in logarithmic coordinates. -/
def E (cost : G → ℝ) (j : Fin 4) (s x : ℝ) : ℝ :=
  log ((ball cost (radius j s x)).card : ℝ)

variable [Group G] {cost : G → ℝ} {j : Fin 4} {s : ℝ}

theorem volume_one (h1 : cost 1 = 0) (hs : 0 < s) (j : Fin 4) (x : ℝ) :
    1 ≤ ((ball cost (radius j s x)).card : ℝ) := by
  have hb : (ball cost (radius j s x)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.le.trans (radius_pos j hs x).le⟩⟩
  exact_mod_cast hb.card_pos

theorem volume_mono (h1 : cost 1 = 0) (hs : 0 < s) (j : Fin 4) :
    Monotone (E cost j s) := by
  intro x y hxy
  refine log_le_log (zero_lt_one.trans_le (volume_one h1 hs j x)) ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro g hg
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hxy)
    (div_nonneg hs.le (by have h := D_pos j; positivity))

variable [DecidableEq G] {n N : ℕ} {F : Finset (Fin n)}
  [∀ t : ℕ, MulAction G (Fin t ↪ Fin n)]

/-- Data available from the earlier block at x. Here N is the current
level, t the level after twice the number of trials in block i. The
price is the grid inequality after allowing for rounding and intervening
blocks. It contains no list-size or volume estimate. -/
structure Past (cost : G → ℝ) (F : Finset (Fin n)) (j : Fin 4) (s x : ℝ)
    (N : ℕ) (u : ℝ) where
  i : Fin 4
  y : ℝ
  hy : 4 ≤ y
  t : ℕ
  ht : 1 ≤ t
  ht' : (t : ℝ) ≤ (n : ℝ) ^ (13 / 100 : ℝ)
  μ : G → ℝ
  law : IsLaw μ
  trace : fixedTrace (Fin t ↪ Fin n) (gram μ) ≤ 3/2
  mass : ∀ m : ℕ, m < 36 →
    1 - ((m:ℝ)+1)*((trials i y : ℝ) / ((d i : ℝ) * y^2)) ≤
      retained (ball cost (radius j s x)) (power μ (m+1))
  price : 0.447 * (radius j s x / (3.05 * s)) ^ a j - 131072 / N ≤
    0.49999 * (1-1/P i y) * ((t : ℝ)/N)
  images_le : ∀ w, ((images (starts F t) (ball cost (radius j s x)) w).card : ℝ) ≤ exp u


/-- The list price at each point of integration. -/
theorem Past.lower {x u : ℝ} (p : Past cost F j s x N u)
    (hL : 1000000 ≤ log (n : ℝ)) (hN : 0 < N) (hs : 0 < s)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    (hinv : ∀ g, cost g⁻¹ = cost g) :
    0.447 * (N * log (n:ℝ)) * exp (a j * (x - log (factor j))) -
      131072 * log (n:ℝ) ≤ u := by
  have hsym : ∀ g ∈ ball cost (radius j s x), g⁻¹ ∈ ball cost (radius j s x) := by
    intro g hg
    simpa [ball, hinv] using hg
  have he : WalkThirtySix.Pstar ((trials p.i p.y : ℝ) / ((d p.i : ℝ)*p.y^2)) =
      P p.i p.y := by unfold WalkThirtySix.Pstar P; ring
  have hp : 15 ≤ P p.i p.y := le_trans (by norm_num) (P_lower p.i p.hy)
  have hl := WalkThirtySix.tuple_list hL p.ht p.ht' hF hsym p.law p.trace
    p.mass (by rw [he]; exact hp) p.images_le
  rw [he] at hl
  have hr := p.price
  rw [radius_ratio j hs] at hr
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  replace hr := mul_le_mul_of_nonneg_right hr hN'.le
  rw [sub_mul, div_mul_cancel₀ _ hN'.ne', mul_assoc (0.49999 * _),
      div_mul_cancel₀ _ hN'.ne'] at hr
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ log (n:ℝ) by linarith), hl]

/-- The supply of uniform words, for each of the four rows of the final
argument. The two reading estimates and the stabiliser count are the only
hypotheses comparing volumes at different radii. -/
theorem supply (h1 : cost 1 = 0) (hinv : ∀ g, cost g⁻¹ = cost g)
    (hL : 1000000 ≤ log (n : ℝ)) (hN : 0 < N) (hs : 0 < s)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    {u c : ℝ → ℝ} (hmc : Monotone c) (hnc : ∀ x, 0 ≤ c x)
    {ε ζ θ : ℝ} (hθ : 0 ≤ θ)
    (herr : 100 * (ε + 6 * (ζ + 131072 * log (n:ℝ))) + 12 * θ ≤
      0.004 * (N * log (n:ℝ)))
    (hpast : ∀ x ∈ Icc (-100 : ℝ) 0, Nonempty (Past cost F j s x N (u x)))
    (hstab : ∀ x ∈ Icc (-100 : ℝ) 0, 6 * u x ≤
      E cost j s (x + log (WalkIntegral.A 6)) - E cost j s x +
        ∑ k ∈ Finset.range 6, c (x + log (WalkIntegral.A k)) + ε)
    (hread : ∀ k < 6, ∀ x ∈ Icc (-100 : ℝ) 0, 2 * c (x + log (WalkIntegral.A k)) ≤
      c (x + log (WalkSigned.b k)) + (E cost j s (x + log (WalkSigned.long k)) - E cost j s (x + log (WalkSigned.b k))) + ζ)
    (hshort : ∀ k < 6, ∀ x ∈ Icc (log (WalkIntegral.A k)) (log (WalkSigned.b k)),
      c x ≤ E cost j s (x + log 2.46) - E cost j s x + θ) :
    exp ((nu j + 0.0001) * (N * log (n:ℝ))) ≤
      ((ball cost (s / (D j * √(d j : ℝ)))).card : ℝ) := by

  have hT : 0 < (N:ℝ) * log (n:ℝ) :=
    mul_pos (by positivity) (by linarith)
  have hv := WalkVolume.volume j (volume_mono h1 hs j)
    (fun x => log_nonneg (volume_one h1 hs j x)) hmc hnc hT hθ herr
    (fun x hx => (hpast x hx).elim (fun p => p.lower hL hN hs hF hinv))
    hstab hread hshort
  have hp := zero_lt_one.trans_le (volume_one h1 hs j (log 112))
  unfold E at hv
  rw [← radius_end]
  exact (le_log_iff_exp_le hp).mp hv

end Six.WalkSupply
end
end
