import Improved.FastTrace
import Improved.Standard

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
theorem all_end_costs :
    ∀ᶠ n : ℕ in atTop, ∀ {a p : ℝ}, 1/10^11 ≤ a →
      287/100 * log (1/a) + 1/100 ≤ p → EndCost n a p := by
  obtain ⟨m,hm,C,whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,absorb (m:ℝ) (by norm_num : (0:ℝ)<1/100),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn small big
  intro a p ha hp t S r gen hr past hl level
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

end Diameter250.Fast

namespace Diameter250

/-- A common degree threshold for all choices of the tuple and volume
exponents in the specified interval. The exponent in the conclusion includes
the small-support alternative and the cost of producing the first law. -/
theorem section_four_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ {a δ : ℝ} {S : Finset (A n)} {r : ℝ},
      1/10^11 ≤ a → a + 2/10^12 ≤ δ → δ ≤ 1/1000 →
      Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ r →
      Level S r (start n) → (n:ℝ)^δ ≤ volume S r →
      diam S ≤ (n:ℝ)^(max 33 (287/100 * log (1/a) + 102/100)) * r := by
  filter_upwards [eventually_room, Fast.all_end_costs] with n hn finish
  intro a δ S r ha gap hd gen hr law high
  refine volume_exit (p:=287/100 * log (1/a) + 1/100) hn ha gap hd
    (@finish a _ ha le_rfl) (le_max_left _ _) ?_ gen hr law high
  apply le_trans _ (le_max_right _ _)
  linarith only

/-- Use the largest admissible tuple exponent for each volume threshold.
The order of the quantifiers allows the threshold to depend on the ball. -/
theorem section_four_by_volume :
    ∀ᶠ n : ℕ in atTop, ∀ {δ : ℝ} {S : Finset (A n)} {r : ℝ},
      12/10^12 ≤ δ → δ ≤ 1/1000 →
      Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ r →
      Level S r (start n) → (n:ℝ)^δ ≤ volume S r →
      diam S ≤ (n:ℝ)^(max 33 (287/100 * log (1/(δ - 2/10^12)) + 102/100)) * r := by
  filter_upwards [section_four_uniform] with n h
  intro δ S r hd u gen hr law high
  exact h (a:=δ - 2/10^12) (by linarith only [hd]) (by linarith) u gen hr law high

/-- Apply the uniform formula with a numerical upper bound on its exponent. -/
theorem section_four_at {a δ q : ℝ}
    (ha : 1/10^11 ≤ a) (gap : a + 2/10^12 ≤ δ) (hd : δ ≤ 1/1000)
    (low : 33 ≤ q) (cost : 287/100 * log (1/a) + 102/100 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {r : ℝ},
      Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ r →
      Level S r (start n) → (n:ℝ)^δ ≤ volume S r →
      diam S ≤ (n:ℝ)^q * r := by
  filter_upwards [eventually_room, section_four_uniform] with n hn h
  intro S r gen hr law high
  exact (h ha gap hd gen hr law high).trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn.one.le (max_le low cost)) (zero_le_one.trans hr))

/-- At the volume threshold of the earlier Section 4, even 47.3 suffices. -/
theorem section_four_original :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {r : ℝ},
      Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ r →
      Level S r (start n) → (n:ℝ)^(1/10^7:ℝ) ≤ volume S r →
      diam S ≤ (n:ℝ)^(473/10:ℝ) * r := by
  have b : log (1 / (9999/10^11:ℝ)) ≤ 16122/1000 := by
    rw [show (1:ℝ)/(9999/10^11) = (10000/9999) * 10^7 by norm_num]
    exact (log_decimal 7 (by norm_num : (0:ℝ) < 10000/9999)).trans (by norm_num)
  exact section_four_at (a:=9999/10^11) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [b])

/-- The lower threshold used in the full diameter argument. -/
theorem section_four_main :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {r : ℝ},
      Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ r →
      Level S r (start n) → (n:ℝ)^(1/10^10:ℝ) ≤ volume S r →
      diam S ≤ (n:ℝ)^(672/10:ℝ) * r := by
  have b : log (1 / (98/10^12:ℝ)) ≤ 23051/1000 := by
    rw [show (1:ℝ)/(98/10^12) = (100/98) * 10^10 by norm_num]
    exact (log_decimal 10 (by norm_num : (0:ℝ) < 100/98)).trans (by norm_num)
  exact section_four_at (a:=98/10^12) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [b])

/-- The threshold produced by the many-fixed-points argument. -/
theorem section_four_fixed :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {r : ℝ},
      Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ r →
      Level S r (start n) → (n:ℝ)^(1/1000:ℝ) ≤ volume S r →
      diam S ≤ (n:ℝ)^(33:ℝ) * r := by
  have b : log (1 / (9/10^4:ℝ)) ≤ 7021/1000 := by
    rw [show (1:ℝ)/(9/10^4) = (10/9) * 10^3 by norm_num]
    exact (log_decimal 3 (by norm_num : (0:ℝ) < 10/9)).trans (by norm_num)
  exact section_four_at (a:=9/10^4) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by linarith only [b])

end Diameter250
