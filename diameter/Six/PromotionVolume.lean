import Six.Assembly

/-! The volume test at the start of the promotion. In paper.tex line 1449
the displacement leaves mass at least .001 in the ball. Relative mixing of
one ordered tuple makes each atom at most twice the inverse tuple count. -/

noncomputable section
namespace Six.PromotionVolume

open Real GroupDiameter Babai.Alt Diameter250 RouteExitKernel OnAlt WalkState
  Vtlean.NonVN

variable {n j t : ℕ} {ord : Ordinary (A n)} {z : OnAlt.Vector n j} {r : ℝ}

/-- Markov's inequality with the simultaneous ordinary length restriction. -/
theorem ball_mass (hr : 1 ≤ r) (μ : Law (A n))
    (short : ∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * r^2)
    (cost : Energy z μ ≤ (0.999 * r)^2) :
    0.001 ≤ μ.pr (· ∈ WalkStabiliser.ball (metric z ord) r) := by
  classical
  let B := WalkStabiliser.ball (metric z ord) r
  have h0 := zero_le_one.trans hr
  have h : r^2 ≤ μ.ex (fun g => TraceFinal.D z g ^ 2 + r^2 * (if g ∈ B then 1 else 0)) := by
    apply μ.const_le_ex_support
    intro g hg
    by_cases hm : g ∈ B
    · rw [ite_eq_left hm, mul_one]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [ite_eq_right hm, mul_zero, add_zero]
    have hD : r < TraceFinal.D z g := by
      by_contra! hD
      apply hm
      apply (WalkStabiliser.mem_ball (metric z ord)).mpr
      change max (TraceFinal.D z g) (√(ord.L g / ord.R)) ≤ r
      refine max_le hD (Real.sqrt_le_iff.mpr ⟨h0, ?_⟩)
      rw [div_le_iff₀ ord.pos, mul_comm]
      exact short g (Law.mem_support.mp hg)
    exact pow_le_pow_left₀ h0 hD.le 2
  rw [Law.ex_add, Law.ex_const_mul, ← RouteExitEnergy.energy_expectation, ← Law.pr_eq] at h
  change 0.001 ≤ μ.pr (· ∈ B)
  apply (mul_le_mul_iff_right₀ (pow_pos (lt_of_lt_of_le zero_lt_one hr) 2)).mp
  linarith only [h, cost, sq_nonneg r]

/-- The image of a single fixed t-tuple bounds each point mass. -/
theorem tuple_mass_bound (hn : Room n) (ht : t ≤ n) (μ : Law (A n))
    (mix : (RandomPrefix.asMean μ).Mixes (Tuples n t) ((n:ℝ)^(-0.105*(t:ℝ))))
    (g : A n) :
    μ.mass g ≤ 2 / (n.descFactorial t : ℝ) := by
  classical
  let x : Tuples n t := Fin.castLEEmb ht
  have he : (n:ℝ)^(-0.105*(t:ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hn.one.le
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hu := (abs_le.mp (Babai.Law.mixes_iff.mp (mix.weaken he) x (g • x))).2
  refine (μ.mass_le_pr (E := fun h => h • x = g • x) rfl).trans ?_
  rw [Law.pr_eq]
  change (RandomPrefix.asMean μ).mean (fun h => if h • x = g • x then 1 else 0) ≤ _
  rw [tuple_card, one_mul] at hu
  rw [div_eq_mul_inv, two_mul]
  exact sub_le_iff_le_add.mp hu

/-- Even when t is close to n we may keep the first half of the factors.
This estimate avoids a spare-letter assumption in the statement. -/
theorem many_tuples (h : 10000 ≤ t) (ht : t ≤ n) :
    2000 * exp (t:ℝ) ≤ (n.descFactorial t : ℝ) := by
  let k := t / 2
  have hk : k ≤ t := Nat.div_le_self _ _
  have hn : 2^6 ≤ n + 1 - k := by dsimp [k]; omega
  have hfac : ((2:ℕ)^6)^k ≤ n.descFactorial t := by
    refine ((Nat.pow_le_pow_left hn k).trans (Nat.pow_sub_le_descFactorial n k)).trans ?_
    have hf : 1 ≤ (n - k).descFactorial (t - k) :=
      Nat.descFactorial_pos.mpr (Nat.sub_le_sub_right ht k)
    rw [← Nat.descFactorial_mul_descFactorial hk]
    exact le_mul_of_one_le_left (Nat.zero_le _) hf
  refine le_trans ?_ (show ((2:ℝ)^6)^k ≤ (n.descFactorial t:ℝ) by exact_mod_cast hfac)
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num)
      (exp_pos _).ne', log_exp, log_pow, log_pow, Nat.cast_ofNat]
  have hk' : (t:ℝ) + 2000 ≤ 3 * (k:ℝ) := by
    exact_mod_cast (show t + 2000 ≤ 3 * k by dsimp [k]; omega)
  linarith only [hk', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000),
    mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) k)]

theorem bound (hn : Room n) (hr : 1 ≤ r) (low : start n ≤ t) (ht : t ≤ n)
    (μ : Law (A n)) (short : ∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * r^2)
    (cost : Energy z μ ≤ (0.999*r)^2)
    (mix : (RandomPrefix.asMean μ).Mixes (Tuples n t) ((n:ℝ)^(-0.105*(t:ℝ)))) :
    (t:ℝ) ≤ log ((WalkStabiliser.ball (metric z ord) r).card : ℝ) := by
  let B := WalkStabiliser.ball (metric z ord) r
  have hmass : 0.001 ≤ ∑ g ∈ B, μ.mass g :=
    (ball_mass hr μ short cost).trans_eq (μ.pr_mem B)
  have hN : 0 < (n.descFactorial t : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr ht)
  have hcard : 0.001 ≤ (B.card:ℝ) * 2 / (n.descFactorial t:ℝ) := by
    refine hmass.trans ((Finset.sum_le_sum (fun g _ => tuple_mass_bound hn ht μ mix g)).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hs : exp (t:ℝ) ≤ (B.card:ℝ) := by
    linarith only [(le_div_iff₀ hN).mp hcard, many_tuples (hn.start_low.trans low) ht]
  exact (Real.le_log_iff_exp_le ((exp_pos _).trans_le hs)).mpr hs

end Six.PromotionVolume
