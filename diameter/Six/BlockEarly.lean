import Six.BlockEntropy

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
