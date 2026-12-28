import Six.BlockStopSize

/-!
# Reset tuples at the fixed-letter stop

In the smaller starting-level case of paper.tex, lines 3230–3240, each
inner route uses a tuple of length `4*p`. Comparison with the largest
tuple gives the same projection path and displacement budget.
-/

namespace Six.BlockStopInnerSize

open Real Diameter250 Babai.Alt RouteLate

variable {n p : ℕ} (hn : Room n) (hp : start n < p)
  (ht : (p:ℝ) ≤ (n:ℝ)^(0.0105:ℝ))

include hn ht in
theorem inner_le :
    4*p ≤ ⌈(n:ℝ)^(0.04795:ℝ)⌉₊ := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  have hl : 4 ≤ log (n:ℝ)^10 :=
    (show (4:ℝ) ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact (mul_le_mul hl ht (Nat.cast_nonneg _) (by positivity)).trans (hn.power (by norm_num))

include hn hp ht

theorem size : 2 ≤ ((4*p:ℕ):ℝ) ∧ 4 * (4*p) ≤ n := by
  have h := (BlockStopSize.size (m := ⌈(n:ℝ)^(0.04795:ℝ)⌉₊) hn rfl).2.2.2
  exact ⟨by exact_mod_cast (show 2 ≤ 4*p by omega),
    (Nat.mul_le_mul_left _ (inner_le hn ht)).trans h⟩

theorem path : 1 ≤ kappa n ∧ kappa n ^ depth 2.057 (4*p) ≤ 2 := by
  have h := BlockStopSize.path (m := ⌈(n:ℝ)^(0.04795:ℝ)⌉₊) hn rfl
  have hm : 0 < ((4*p:ℕ):ℝ) := lt_of_lt_of_le (by norm_num) (size hn hp ht).1
  refine ⟨h.1, le_trans (pow_le_pow_right₀ h.1 ?_) h.2⟩
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2.057)
  exact Real.logb_le_logb_of_le (by norm_num) hm (Nat.cast_le.mpr (inner_le hn ht))

theorem turn_power :
    (2:ℝ)^turns 0.217 (4*p) ≤ ((4*p:ℕ):ℝ)^(0.217:ℝ) := by
  have hm : 1 ≤ ((4*p:ℕ):ℝ) := le_trans (by norm_num) (size hn hp ht).1
  have hm0 := zero_lt_one.trans_le hm
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hx : 0 ≤ logb 2 ((4*p:ℕ):ℝ) := div_nonneg (log_nonneg hm) hl.le
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow hm0]
  apply le_trans (mul_le_mul_of_nonneg_right
    (Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.217) hx)) hl.le)
  rw [logb, mul_assoc, div_mul_cancel₀ _ hl.ne']

private theorem inner_range : 2 ≤ ((4*p:ℕ):ℝ) ∧ 4*p ≤ ⌈(n:ℝ)^(0.04795:ℝ)⌉₊ :=
  ⟨(size hn hp ht).1, inner_le hn ht⟩

theorem small : RouteRec.Small n (4*p) := by
  have h := BlockStopSize.small (m := ⌈(n:ℝ)^(0.04795:ℝ)⌉₊) hn rfl
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (inner_range hn hp ht).2) (by unfold eta; positivity)) (by positivity)

theorem fresh {F : ℝ} (hf : (n:ℝ)^(0.52398:ℝ) ≤ F) :
    ((4*p:ℕ):ℝ) ≤ F^2 / (3 * n) :=
  (Nat.cast_le.mpr (inner_range hn hp ht).2).trans (BlockStopSize.fresh hn rfl hf)


omit hn hp ht in
private theorem absorb {x : ℝ} (hx : 10000000 ≤ x) : 1000*x ≤ Real.exp (0.00001*x) := by
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 10^7 by positivity)
  rw [Real.log_div hx'.ne' (by norm_num), Real.log_pow] at h
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) hx'.ne',
    show (1000:ℝ) = 10^3 by norm_num, Real.log_pow]
  norm_num at h ⊢
  linarith only [hx, h, Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

/-- For reset tuples the available lower bound on the size is logarithmic
in n, so we impose the asymptotic lower threshold on log log n. -/
theorem tree (hlog : 10000000 ≤ Real.log (Real.log (n:ℝ))) :
    NestTree.Tree (depth 2.057 (4*p)) (turns 0.217 (4*p)) (4*p) := by
  let m := 4*p
  have hl : log (n:ℝ) ≤ log (n:ℝ)^2 :=
    le_self_pow₀ (by linarith only [hn.long]) (by decide)
  have hlogm : 10000000 ≤ log (m:ℝ) := by
    apply hlog.trans (Real.log_le_log hn.plus _)
    exact hl.trans ((start_sq n).trans (Nat.cast_le.mpr (show start n ≤ 4*p by omega)))
  have v := CostRoute.opening.1
  have he : (0:ℝ) < 0.217 := by norm_num
  have hl2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hm2 : 2 ≤ (m:ℝ) := (size hn hp ht).1
  have hm1 : 1 ≤ (m:ℝ) := by linarith only [hm2]
  have hm0 : 0 < (m:ℝ) := zero_lt_one.trans_le hm1
  have hlm := log_nonneg hm1
  have hdep : 1 ≤ 2.057 * logb 2 (m:ℝ) := one_le_mul_of_one_le_of_one_le v.d_low.le
    ((le_div_iff₀ hl2).mpr (by rw [one_mul]; exact log_le_log (by norm_num) hm2))
  have hlo := RouteLoss.capacity_lower hm1 he v.split.le hdep
  let B := RouteLoss.space (0.217 / (2.057 - 0.217)) 2 2 * 2.057 / log 2
  have hB : B ≤ 1000 := by
    unfold B RouteLoss.space
    rw [div_le_iff₀ hl2]
    norm_num
    linarith only [Real.log_two_gt_d9]
  let u := CostRoute.tree 0.217 2.057 - 1
  have hu : 0.00001 < u := by unfold u; linarith only [v.entropy_low]
  have ha : B * log (m:ℝ) ≤ (m:ℝ)^u := by
    apply (mul_le_mul_of_nonneg_right hB hlm).trans
    apply (absorb hlogm).trans
    rw [Real.rpow_def_of_pos hm0, mul_comm, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hu.le hlm
  refine NestTree.tree_iff.mpr ⟨Nat.one_le_cast.mp hm1, Nat.cast_le (α := ℝ) |>.mp ?_⟩
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hm0 u)
  change (m:ℝ)^u * (m:ℝ) ≤ _
  rw [← Real.rpow_add_one hm0.ne', show u + 1 = CostRoute.tree 0.217 2.057 by unfold u; ring]
  exact hlo.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))

end Six.BlockStopInnerSize
