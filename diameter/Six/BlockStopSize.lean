import Six.RouteRec

/-!
# Exact route at the first large fixed-letter stop

The opening in paper.tex, lines 3235–3240, uses a smaller tuple than the
later table. We specialize the estimates of RouteLateCost to this one
tuple, using the certified opening weights from CostRoute.opening.
-/

namespace Six.BlockStopSize

open Real Vtlean.NonVN Diameter250 RouteLate

variable {n m : ℕ} (hn : Room n) (hm : m = ⌈(n:ℝ)^(0.04795:ℝ)⌉₊)
include hn hm

theorem size :
    2 ≤ (m:ℝ) ∧ (n:ℝ)^(0.04795:ℝ) ≤ m ∧ (m:ℝ) ≤ 2 * (n:ℝ)^(0.04795:ℝ) ∧ 4*m ≤ n := by
  have hL : 8 ≤ log (n:ℝ) ^ 10 :=
    (show 8 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have ha := hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (show 1/10^12 ≤ (0.04795:ℝ) by norm_num))
  have hb : (n:ℝ)^(0.04795:ℝ) ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hc : (m:ℝ) ≤ 2 * (n:ℝ)^(0.04795:ℝ) := by
    rw [hm]
    linarith only [Nat.ceil_lt_add_one (rpow_pos_of_pos hn.pos (0.04795:ℝ)).le, ha, hL]
  refine ⟨by linarith only [hL,ha,hb], hb,hc,?_⟩
  have hz := hn.power (x := (0.04795:ℝ)) (y := 1) (by norm_num)
  rw [rpow_one] at hz
  have ht : 4*(m:ℝ) ≤ n := by
    linarith only [hc, hz, mul_le_mul_of_nonneg_right hL (rpow_pos_of_pos hn.pos (0.04795:ℝ)).le]
  exact_mod_cast ht

theorem depth_bound :
    (depth 2.057 m : ℝ) ≤ 200 * log (n:ℝ) := by
  obtain ⟨hm2,_,_,hmn⟩ := size hn hm
  have hl : 1/2 ≤ log 2 := half_le_log_two
  have hlog : logb 2 (m:ℝ) ≤ 2 * log (n:ℝ) := by
    apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
    have hi : (m:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    linarith only [log_le_log (show 0 < (m:ℝ) by linarith) hi,
      mul_le_mul_of_nonneg_left hl hn.plus.le]
  have hd : 0 ≤ (2.057:ℝ) := zero_le_one.trans CostRoute.opening.1.d_low.le
  have hu := mul_le_mul_of_nonneg_left hlog hd
  have hx : 0 ≤ logb 2 (m:ℝ) :=
    div_nonneg (log_nonneg (by linarith only [hm2])) (by linarith only [hl])
  unfold depth
  linarith only [Nat.ceil_lt_add_one (mul_nonneg hd hx), hu,hn.long]

theorem path :
    1 ≤ kappa n ∧ kappa n ^ depth 2.057 m ≤ 2 := by
  have ht : 400 ≤ log (n:ℝ) := by linarith only [hn.long]
  exact RouteNode.conditioning_path (by linarith only [ht])
    (by linarith only [depth_bound hn hm, mul_le_mul_of_nonneg_right ht hn.plus.le]) le_rfl

theorem turn_power :
    (2:ℝ)^turns 0.217 m ≤ 2 * (n:ℝ)^(0.04795*0.217:ℝ) := by
  obtain ⟨hm2,_,hm',_⟩ := size hn hm
  have hm0 : 0 < (m:ℝ) := by linarith only [hm2]
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have he : 0 ≤ (0.217:ℝ) := le_trans (by norm_num) CostRoute.opening.1.e_low
  have hx : 0 ≤ logb 2 (m:ℝ) := div_nonneg (log_nonneg (by linarith only [hm2])) hl.le
  have ht : (2:ℝ)^turns 0.217 m ≤ (m:ℝ)^(0.217:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_rpow hm0]
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg he hx)) hl.le)
    rw [logb, mul_assoc, div_mul_cancel₀ _ hl.ne']
  rw [rpow_mul hn.pos.le]
  refine ht.trans ((Real.rpow_le_rpow hm0.le hm' he).trans ?_)
  rw [mul_rpow (by norm_num) (rpow_pos_of_pos hn.pos _).le]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith only [CostRoute.opening.1.e_high] : (0.217:ℝ) ≤ 1)).trans_eq (rpow_one _)) (by positivity)

theorem projection :
    (RouteLate.projectionSize n m 0.217 : ℝ) ≤
      (n:ℝ)^(0.0105:ℝ) := by
  have hp := hn.plus
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have hc : 200001 ≤ log (n:ℝ)^9 :=
    (show 200001 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hl (by decide))
  have h1 : 1 ≤ (n:ℝ)^(0.04795*0.217:ℝ) :=
    one_le_rpow hn.one.le (mul_nonneg (by norm_num)
      (by linarith only [CostRoute.opening.1.e_low]))
  have hc' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp.le)
    (zero_le_one.trans h1)
  rw [← pow_succ, show (9:ℕ)+1 = 10 by decide] at hc'
  unfold RouteLate.projectionSize
  apply le_trans _ (hn.power (x := 0.04795*0.217) (by norm_num))
  linarith only [hc', one_le_mul_of_one_le_of_one_le hl h1,
    mul_le_mul_of_nonneg_right (turn_power hn hm) hp.le, Nat.ceil_lt_add_one
    (show 0 ≤ 100000 * (2:ℝ)^turns 0.217 m * log (n:ℝ) by positivity)]

theorem fresh {F : ℝ}
    (hf : (n:ℝ)^(0.52398:ℝ) ≤ F) : (m:ℝ) ≤ F^2 / (3 * n) := by
  have hl : 6 ≤ log (n:ℝ)^10 :=
    (show 6 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have hp := hn.power (x := (0.04795:ℝ)) (y := 2 * (0.52398:ℝ) - 1)
    (by norm_num)
  have hq : 3 * (m:ℝ) ≤ (n:ℝ)^(2 * (0.52398:ℝ) - 1) := by
    linarith only [hp, (size hn hm).2.2.1, mul_le_mul_of_nonneg_right hl
      (rpow_pos_of_pos hn.pos (0.04795:ℝ)).le]
  rw [rpow_sub hn.pos, rpow_one, mul_comm (2:ℝ), rpow_mul hn.pos.le, rpow_two] at hq
  have hr := mul_pos (show (0:ℝ) < 3 by norm_num) hn.pos
  rw [le_div_iff₀ hr]
  rw [le_div_iff₀ hn.pos] at hq
  linarith only [hq, pow_le_pow_left₀ (rpow_pos_of_pos hn.pos _).le hf 2]

/-- The whole tuple is in the exact part of the recursion. -/
theorem small : RouteRec.Small n m := by
  have hl : 2 ≤ log (n:ℝ)^6 :=
    (show (2:ℝ) ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have hl' : 2 * log (n:ℝ)^4 ≤ log (n:ℝ)^10 := by
    rw [show 10 = 6 + 4 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have hbound : (m:ℝ) * log (n:ℝ)^4 ≤ (n:ℝ)^(0.1158:ℝ) := by
    apply le_trans _ (hn.power (x := 0.04795) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right (size hn hm).2.2.1
      (show 0 ≤ log (n:ℝ)^4 by positivity),
      mul_le_mul_of_nonneg_right hl' (rpow_pos_of_pos hn.pos 0.04795).le]
  rw [RouteRec.Small, eta, mul_right_comm, rpow_neg hn.pos.le, ← div_eq_mul_inv,
    div_le_iff₀ (rpow_pos_of_pos hn.pos _), one_mul]
  exact hbound

/-- The floor on right turns and the ceiling on depth still give enough
leaves for this exact tuple. -/
theorem tree : NestTree.Tree (depth 2.057 m) (turns 0.217 m) m := by
  have v := CostRoute.opening.1
  have he : (0:ℝ) < 0.217 := by norm_num
  have hlog := log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨hm2,hmu,_,hmn⟩ := size hn hm
  have hm1 : 1 ≤ (m:ℝ) := by linarith only [hm2]
  have hm0 : 0 < (m:ℝ) := zero_lt_one.trans_le hm1
  have hlm := log_nonneg hm1
  have hdep : 1 ≤ 2.057 * logb 2 (m:ℝ) := one_le_mul_of_one_le_of_one_le v.d_low.le
    ((le_div_iff₀ hlog).mpr (by rw [one_mul]; exact log_le_log (by norm_num) hm2))
  have hlo := RouteLoss.capacity_lower hm1 he v.split.le hdep
  let B := RouteLoss.space (0.217 / (2.057 - 0.217)) 2 2 * 2.057 / log 2
  have hB : B ≤ 10^9 := by
    unfold B RouteLoss.space
    rw [div_le_iff₀ hlog]
    norm_num
    linarith only [half_le_log_two]
  have hm' : log (m:ℝ) ≤ log (n:ℝ) := log_le_log hm0 (Nat.cast_le.mpr (by omega))
  have hL : 10^9 ≤ log (n:ℝ)^9 :=
    (show 10^9 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  let p := CostRoute.tree 0.217 2.057 - 1
  have hp : 0.00001 < p := by unfold p; linarith only [v.entropy_low]
  have ha : B * log (m:ℝ) ≤ (m:ℝ)^p := by
    refine le_trans (mul_le_mul hB hm' hlm (by norm_num)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hL hn.plus.le) ?_
    rw [← pow_succ, show (9:ℕ)+1=10 by decide]
    have hu : 1/10^12 ≤ 0.04795 * p := by linarith only [hp]
    apply le_trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le hu))
    rw [rpow_mul hn.pos.le]
    exact Real.rpow_le_rpow (by positivity) hmu (by linarith only [hp])
  refine NestTree.tree_iff.mpr ⟨Nat.one_le_cast.mp hm1, Nat.cast_le (α := ℝ) |>.mp ?_⟩
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hm0 p)
  rw [← Real.rpow_add_one hm0.ne', show p + 1 = CostRoute.tree 0.217 2.057 by unfold p; ring]
  exact hlo.trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))

end Six.BlockStopSize
