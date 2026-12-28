import Six.Reduction
import Six.BlockRatio

/-!
The tuple sizes at the starts of the two walks in paper.tex 2512–2516
and 3238–3246. We bound the rounding thresholds of 2750–2777 and 2810–2832
using the same rational estimates for the four rows as in Six.BlockCap.
-/

namespace Six.SeedScale
open Real Diameter250 Babai.Alt CostWalk
open BlockNext BlockRatio BlockCap BlockRound

private lemma gap_bound {v w r : ℝ} (hv : 0 < v) (hw : 0 < w) (hr : r ≤ 131072)
    (h : log v + 0.000001 ≤ log w) :
    v * r / (w - v) ≤ 200000000000 := by
  have hlog := log_le_sub_one_of_pos (div_pos hw hv)
  rw [log_div hw.ne' hv.ne'] at hlog
  have h1 : 1.000001 * v ≤ w := by
    apply (le_div_iff₀ hv).mp
    linarith only [h, hlog]
  apply (div_le_iff₀ (by linarith only [hv, h1] : 0 < w-v)).mpr
  linarith only [h1, hv, mul_le_mul_of_nonneg_left hr hv.le]

private lemma remaining (i : Fin 4) : (((M i - d i : ℕ)) : ℝ) ≤ 131072 := by
  exact_mod_cast (Nat.sub_le (M i) (d i)).trans (M_le i)

private lemma row_bound (i : Fin 4) : BlockAux.rowCutoff i ≤ 10^12 := by
  have hn : 1 ≤ nu i := by fin_cases i <;> norm_num [nu]
  have hgap : log (BlockAux.factor i) + 0.000001 ≤ log (nu i) := by
    have hn' := le_log_one_add_of_nonneg (sub_nonneg.mpr hn)
    rw [show 1 + (nu i - 1) = nu i by ring] at hn'
    rw [BlockAux.factor, log_exp]
    apply le_trans _ hn'
    apply (add_le_add_left (mul_le_mul_of_nonneg_left (harmonic_le i)
      (add_nonneg (B_pos i).le (show 0 ≤ (0.000003:ℝ) by norm_num))) 0.000001).trans
    fin_cases i <;> norm_num [nu, B, harmUpper]
  have hcut := gap_bound (exp_pos _) (zero_lt_one.trans_le hn) (remaining i) hgap
  have h1 : (M i : ℝ) / 0.000003 ≤ 200000000000 := by
    have hM : (M i : ℝ) ≤ 131072 := by exact_mod_cast M_le i
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 0.000003)).mpr; linarith only [hM]
  have hmax := max_le h1 hcut
  have hfloor := Nat.floor_le_of_le (n := 200000000000) (hmax.trans (by norm_num))
  exact (Nat.add_le_add_right hfloor 1).trans (by decide)

private lemma threshold_bound (i : Fin 4) : threshold i ≤ 10^12 := by
  have hp : 0 < G (d i) (M i) (B i) :=
    zero_lt_one.trans_le (G_one_le _ _ (B_pos i).le)
  have hs := Real.rpow_pos_of_pos (S_pos i) (a i)
  have hgap : log (G (d i) (M i) (B i)) + 0.000001 ≤ log (S i ^ a i) := by
    have hg := log_le_log hp (G_le_exp _ _ (B_pos i).le)
    rw [log_exp] at hg
    rw [log_rpow (S_pos i)]
    refine le_trans (add_le_add_left
      (hg.trans (mul_le_mul_of_nonneg_left (harmonic_le i) (B_pos i).le)) _) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_S_lower i) (a_nonneg i))
    fin_cases i <;> norm_num [B, harmUpper, a, scaleLower]
  exact Nat.ceil_le.mpr ((gap_bound hp hs (remaining i) hgap).trans (by norm_num))

/-- Both kinds of rounding fit below a single explicit integer. -/
theorem minimum_bound : minimumSize ≤ 10^12 := by
  unfold minimumSize BlockAux.cutoff
  exact max_le (Finset.sup_le fun i _ => row_bound i)
    (Finset.sup_le fun i _ => threshold_bound i)

variable {n : ℕ} {x : ℝ}

/-- The small tuple length is the actual initial level of the walk.
At twice that level the atom is still small enough for the gap estimate. -/
theorem bounds (hn : Room n) (hl : 0.0158 ≤ x) (hh : x ≤ 0.04795)
    (m : ℝ) (hm : m * exp ((n:ℝ)^x) ≤ 1) (hm0 : 0 ≤ m) :
    ∃ (b : ℕ) (η : ℝ), start n < initial n x ∧ initial n x < b ∧ 3*b ≤ n ∧
      (n:ℝ)^b * m ≤ 1/6 ∧ 20 ≤ ((start n:ℝ)-1)*η ∧
      (initial n x:ℝ)/b ≤ (n:ℝ)^(-η) ∧
      minimumSize ≤ initial n x ∧ (initial n x:ℝ) ≤ (n:ℝ)^x := by
  let t := initial n x
  let η := log 2 / log (n:ℝ)
  have hp := hn.plus
  have hL : 1 < log (n:ℝ) := by linarith only [hn.long]
  have hs : 40 * log (n:ℝ) + 1 ≤ (start n:ℝ) := by
    apply le_trans _ (start_sq n)
    linarith only [hn.long, mul_le_mul_of_nonneg_right
      (show 41 ≤ log (n:ℝ) by linarith only [hn.long]) hp.le]
  have hbig : (10:ℕ)^12 ≤ start n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hs, hn.long]
  have hmore : start n < t := by
    have h10 := hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (show 1/10^12 ≤ x by linarith only [hl]))
    have h8 : (log (n:ℝ))^8 ≤ (n:ℝ)^x / (log (n:ℝ))^2 := by
      rw [le_div_iff₀ (by positivity)]
      exact (le_of_eq (by ring : (log (n:ℝ))^8 * log (n:ℝ)^2 = log (n:ℝ)^10)).trans h10
    apply Nat.le_floor
    rw [Nat.cast_succ]
    have h3 : 2 ≤ log (n:ℝ)^3 :=
      (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hL.le (by decide))
    have h5 : 1 ≤ log (n:ℝ)^5 := one_le_pow₀ hL.le
    linarith only [hn.start_le, h8, h5,
      mul_le_mul_of_nonneg_left h3 (pow_nonneg hp.le 5)]
  have ht : 0 < t := Nat.zero_lt_of_lt hmore
  have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hfloor : (t:ℝ) ≤ (n:ℝ)^x / (log (n:ℝ))^2 := Nat.floor_le (by positivity)
  have htop := hfloor.trans (div_le_self (by positivity) (one_le_pow₀ hL.le))
  refine ⟨2*t, η, hmore, show t < 2*t by omega, ?_, ?_, ?_, ?_,
    minimum_bound.trans (hbig.trans hmore.le), htop⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    have h10 : 6 ≤ log (n:ℝ)^10 :=
      (show 6 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hL.le (by decide))
    have h := hn.power (x := x) (y := 1) (by linarith only [hh])
    rw [rpow_one] at h
    linarith only [h, htop, mul_le_mul_of_nonneg_right h10 (rpow_pos_of_pos hn.pos x).le]
  · have hL4 := mul_le_mul_of_nonneg_right
      (show 4 ≤ log (n:ℝ) by linarith only [hn.long]) hp.le
    have htl : 4 * ((t:ℝ) * log (n:ℝ)) ≤ (n:ℝ)^x := by
      linarith only [(le_div_iff₀ (by positivity : 0 < log (n:ℝ)^2)).mp hfloor,
        mul_le_mul_of_nonneg_left hL4 ht0.le]
    have h1t := le_mul_of_one_le_left hp.le (Nat.one_le_cast.mpr ht)
    have absorb : 6 * (n:ℝ)^(2*t) ≤ exp ((n:ℝ)^x) := by
      have np := hn.pos
      rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by norm_num)
        (by positivity), log_pow, log_exp]
      push_cast
      linarith only [htl, h1t, hn.long, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith only [mul_le_mul_of_nonneg_left absorb hm0, hm]
  · unfold η
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith only [hs, mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ log 2 by linarith only [Real.log_two_gt_d9])
      (show 0 ≤ (start n:ℝ) - 1 by linarith only [hs, hp])]
  · change (t:ℝ) / ↑(2*t) ≤ (n:ℝ)^(-η)
    rw [show (t:ℝ) / ↑(2*t) = (2:ℝ)⁻¹ by push_cast; field_simp]
    rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hn.pos _),
      log_inv, log_rpow hn.pos, neg_mul, show η * log (n:ℝ) = log 2 from
        div_mul_cancel₀ _ hp.ne']

end Six.SeedScale
