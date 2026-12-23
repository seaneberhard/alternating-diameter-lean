import Improved.FastTrace
import Improved.Window

/-!
# Completing the faster terminal argument

The number of independent copies of a single measure is enough.  This
avoids an additional rounding cost and works for arbitrary real weights.
-/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Fast
variable {n t : ℕ} {a p : ℝ}

/-- Repeated squaring, stopped at a third of the coordinates. -/
theorem climb {t : ℕ} (hn : Room n) (past : PastThreshold n t) (ready : Ready n t) :
    ∃ q : ℕ, q * (242/(1000*log (n:ℝ))) ≤ log (log n) - log (log t) ∧
      ∀ μ : Law (Perm (Fin n)), Mixes μ t → Mixes (μ^(2^q:ℕ)) (n/3) := by
  by_cases third : 3*t ≤ n
  · obtain ⟨v,h,step⟩ := exists_jump hn past ready
    have more := step.up
    have top : v ≤ n := by have := step.le; have := step.size; omega
    have next : Ready n v := le_trans ready (log_le_log past.t_pos (Nat.cast_le.mpr more.le))
    obtain ⟨q,hq,rest⟩ := climb (t:=v) hn (past.mono more.le top) next
    refine ⟨q+1, ?_, ?_⟩
    · rw [Nat.cast_add,Nat.cast_one, add_mul, one_mul]
      linarith only [hq,step.progress]
    intro μ hμ
    rw [pow_succ' (2:ℕ),pow_mul,sq]
    exact rest _ (double hn past ready step third hμ hμ)
  refine ⟨0,?_,?_⟩
  · rw [Nat.cast_zero, zero_mul, sub_nonneg]
    exact log_le_log (zero_lt_one.trans_le past.one_le_log_t) past.log_le
  intro μ hμ
  rw [pow_zero,pow_one]
  exact hμ.mono (by omega)
termination_by n-t
decreasing_by omega

lemma factor_count (past : PastThreshold n t) (ha : 0 < a)
    (hl : a * log (n:ℝ) ≤ log (t:ℝ)) {q : ℕ}
    (steps : q * (242/(1000*log (n:ℝ))) ≤ log (log n) - log (log t)) :
    ((2^q:ℕ):ℝ) ≤ (n:ℝ)^(287/100 * log (1/a)) := by
  have l := past.log_n_pos
  have diff : log (log n) - log (log t) ≤ log (1/a) := by
    rw [one_div, log_inv]
    have b := log_le_log (mul_pos ha l) hl
    rw [log_mul ha.ne' l.ne'] at b
    linarith only [b]
  have bound := steps.trans diff
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at bound
  rw [Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (by positivity)
    (rpow_pos_of_pos past.n_pos _), log_pow,log_rpow past.n_pos]
  linarith only [bound,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) q),Nat.cast_nonneg (α:=ℝ) q]

lemma power_support {S : Finset (A n)} {r : ℝ} (hr : 0 ≤ r)
    (μ : Law (Perm (Fin n))) (hs : ∀ g ∈ μ.support, ∃ a ∈ ball S r, a.val = g)
    (m : ℕ) : ∀ g ∈ (μ^m).support, ∃ a ∈ ball S (m*r), a.val = g := by
  have w : ∀ g ∈ (List.replicate m μ).prod.support,
      ∃ a ∈ ball S ((List.replicate m μ).length * r), a.val = g := by
    intro g hg
    refine product_support hr _ ?_ hg
    intro xi hxi
    rw [(List.mem_replicate.mp hxi).2]
    exact hs
  simpa only [List.prod_replicate,List.length_replicate] using w

/-- The factor 2.87 replaces 30 when the tuple count is polynomial in n. -/
theorem end_cost (ha : 1/10^11 ≤ a) (hp : 287/100 * log (1/a) + 1/100 ≤ p) :
    ∀ᶠ n : ℕ in atTop, EndCost n a p := by
  obtain ⟨m,hm,C,whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,absorb (m:ℝ) (by norm_num : (0:ℝ)<1/100),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn small big
  intro t S r gen hr past hl level
  have pn : 5 ≤ n := le_trans (by decide) hn.size
  have ready : Ready n t := by
    unfold Ready
    linarith only [hl,mul_le_mul_of_nonneg_right ha hn.plus.le]
  obtain ⟨q,hq,all⟩ := climb hn past ready
  obtain ⟨-,μ,mixes⟩ := level
  have ht := past.two_le
  have m0 := liftLaw_mixes past.le (precision_lt (by omega) (by omega)).le mixes
  let η := (liftLaw μ)^(2^q:ℕ)
  have m1 : Mixes η (n/3) := all _ m0
  have u := whole n (by omega) (List.replicate m η)
    (by intro ν hν;rw [(List.mem_replicate.mp hν).2];exact m1) (by simp)
  rw [List.prod_replicate] at u
  have hs := power_support (S:=S) hr (liftLaw μ) (fun _ hg => liftLaw_support μ hg) (2^q)
  have hs' := power_support (S:=S) (by positivity : 0 ≤ ((2^q:ℕ):ℝ)*r) η hs m
  have d := coverage pn gen (by positivity) hs' u ((div_lt_one hn.pos).mpr big)
  rw [← mul_assoc] at d
  apply d.trans
  apply mul_le_mul_of_nonneg_right _ hr
  have num := factor_count past (lt_of_lt_of_le (by norm_num) ha) hl hq
  apply (mul_le_mul small num (by positivity) (by positivity)).trans
  rw [← Real.rpow_add hn.pos,add_comm]
  exact rpow_le_rpow_of_exponent_le hn.one.le hp

theorem exits_fast : ∀ᶠ n : ℕ in atTop, Exits n (675/10) := by
  have h := end_cost (by norm_num [aVol] : 1/10^11 ≤ aVol)
    (by linarith only [log_aVol] : 287/100*log (1/aVol)+1/100 ≤ 6645/100)
  have h' := end_cost (by norm_num [aFix] : 1/10^11 ≤ aFix)
    (by linarith only [log_aFix] : 287/100*log (1/aFix)+1/100 ≤ 21)
  filter_upwards [eventually_room,h,h'] with n hn x y
  exact exits hn x y (by norm_num) (by norm_num) (by norm_num)

end Diameter250.Fast
