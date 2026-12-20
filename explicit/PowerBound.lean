import Sharp

/-!
# What superquadratic growth changes

This file separates the
effect of a growth exponent α > 2. Any fixed positive power of n suffices
for the input volume, with a threshold depending on the growth constants.
In particular the radius already used for the first tuple law suffices.
-/

noncomputable section
open Real Vtlean.NonVN
namespace Babai
open Alt Sharp

variable {n : ℕ} {S : Finset (A n)} {c α ε A₀ : ℝ}

/-- Threshold on log n for reaching a prescribed multiple of its square. -/
def entryThreshold (A₀ c α ε : ℝ) := (A₀/(c*ε^α))^((α-2)⁻¹)

/-- An arbitrarily small fixed positive power of n buys the log-volume. -/
theorem growth_entry (gr : GrowthAt S c α) (hc : 0 < c) (ha : 2 < α)
    (he : 0 < ε) (hA : 0 < A₀) (hn : 1 ≤ (n:ℝ))
    (hl : entryThreshold A₀ c α ε ≤ log (n:ℝ)) (hd : (n:ℝ)^ε < diam S) :
    A₀ * log (n:ℝ)^2 ≤ volume S ((n:ℝ)^ε) := by
  have ap := sub_pos.mpr ha
  have p := zero_lt_one.trans_le hn
  have l := log_nonneg hn
  have ge := rpow_le_rpow (by unfold entryThreshold; positivity) hl ap.le
  rw [entryThreshold,Real.rpow_inv_rpow (by positivity) ap.ne'] at ge
  have b := (div_le_iff₀ (by positivity : 0 < c*ε^α)).mp ge
  refine (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans ?_
  apply le_trans _ (gr _ (one_le_rpow hn he.le) hd)
  rw [log_rpow p, Real.mul_rpow he.le l]
  have e : log (n:ℝ)^α = log (n:ℝ)^(α-2) * log (n:ℝ)^2 := by
    rw [← Real.rpow_two,← Real.rpow_add_of_nonneg l ap.le (by norm_num),sub_add_cancel]
  rw [e]
  exact le_of_eq (by ring)

theorem price_at_endpoint : (2:ℝ)/(1+3000000/1900000) = 38/49 := by norm_num


def growthCut (c α : ℝ) := max cutoff (entryThreshold (36*Slot.requirement) c α 15011)

theorem after_superquadratic (hc : 0 < c) (ha : 2 < α) (gr : GrowthAt S c α)
    (high : growthCut c α ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ n^(75000:ℕ) := by
  have hh := (le_max_left _ _).trans high
  have hl := cutoff_low.trans hh
  have hn : Large n := by
    refine ⟨Nat.cast_le (α:=ℝ) |>.mp ?_, (by linarith only [hl])⟩
    exact le_trans (by norm_num) (hl.trans (Real.log_le_self (Nat.cast_nonneg n)))
  have nn := hn.one.le
  have np := hn.pos
  let R := (n:ℝ)^(15011:ℝ)
  have hr : 1 ≤ R := one_le_rpow nn (by positivity)
  apply Nat.cast_le (α:=ℝ) |>.mp
  change diam S ≤ _
  rw [Nat.cast_pow, ← Real.rpow_natCast (n:ℝ) (75000)]
  rcases le_or_gt (diam S) R with done | more
  · exact done.trans (rpow_le_rpow_of_exponent_le nn (by norm_num))

  have v := growth_entry gr hc ha (by norm_num : (0:ℝ) < 15011)
    (by have := Slot.requirement_pos;positivity : (0:ℝ) < 36*Slot.requirement) nn ((le_max_right _ _).trans high) more
  have input : Boot.LightInput S (36*Slot.requirement) R := by
    refine ⟨hr,v,?_⟩
    have m : (15002:ℝ) ≤ n :=
      le_trans (by norm_num) (hl.trans (Real.log_le_self (Nat.cast_nonneg n)))
    apply (fixed_level gen (k:=15000) (by exact_mod_cast m)).radius
    apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ nn))
    rw [←Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le nn (by norm_num)
  have l := Boot.start_explicit n hn hl S R input
  have r := one_le_mul_of_one_le_of_one_le (one_le_rpow nn
    (Boot.Quick.total_nonneg (by positivity : 0 ≤ (2300:ℝ)))) hr
  apply (after_start hn hh gen r l).trans
  unfold R
  rw [←Real.rpow_add np, ←Real.rpow_add np]
  apply rpow_le_rpow_of_exponent_le nn
  norm_num [Boot.Quick.total, Boot.Quick.spent, Boot.Quick.quickFee, Boot.Quick.quickToll, Boot.Quick.phaseRate]


/-- For the conditional version only the prefactor uses c and α. -/
def growthOverhead (c α : ℝ) : ℕ := ⌈exp (exp (growthCut c α) * growthCut c α)⌉₊

lemma growthOverhead_one (c α : ℝ) : 1 ≤ growthOverhead c α := by
  have : 0 ≤ growthCut c α := le_trans (by norm_num : 0 ≤ (10:ℝ)^60) (cutoff_low.trans (le_max_left _ _))
  exact Nat.one_le_cast (α:=ℝ) |>.mp ((Real.one_le_exp
    (by positivity : 0 ≤ exp (growthCut c α) * growthCut c α)).trans (Nat.le_ceil _))

theorem below_growth {c α : ℝ} (np : 0 < n) (hl : log (n:ℝ) ≤ (growthCut c α))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ growthOverhead c α := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (crude gen).trans
  refine le_trans ?_ (Nat.le_ceil _)
  have p : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have nn : (n:ℝ) ≤ exp (growthCut c α) := by
    simpa only [Real.exp_log p] using Real.exp_le_exp.mpr hl
  rw [←Real.log_le_log_iff (pow_pos p _) (Real.exp_pos _), Real.log_pow, Real.log_exp]
  exact mul_le_mul nn hl (Real.log_natCast_nonneg _) (Real.exp_pos _).le

theorem conditional_diameter (hc : 0 < c) (ha : 2 < α)
    (gr : ∀ n ≥ 5, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ → GrowthAt S c α)
    (n : ℕ) (S : Set (alternatingGroup (Fin n))) (gen : Subgroup.closure S = ⊤) :
    (SimpleGraph.mulCayley S).diam ≤ growthOverhead c α * n^(75000:ℕ) := by
  classical
  rcases subsingleton_or_nontrivial (A n) with hs|hn
  · rw [SimpleGraph.diam_eq_zero.mpr (.inr hs)]
    exact Nat.zero_le _
  have h : Subgroup.closure (S.toFinset : Set (A n)) = ⊤ := by
    simpa only [Set.coe_toFinset] using gen
  have np : 0 < n := by
    by_contra! bad
    have : n = 0 := by omega
    subst n
    exact not_nontrivial (A 0) hn
  have e : (SimpleGraph.mulCayley (S.toFinset : Set (A n))).diam ≤
      growthOverhead c α * n^(75000:ℕ) := by
    rcases le_total (growthCut c α) (log (n:ℝ)) with high|low
    · have h5 : 5 ≤ n := Nat.cast_le (α:=ℝ) |>.mp
        (le_trans ((by norm_num : (↑(5:ℕ):ℝ) ≤ 10^60).trans cutoff_low)
          ((le_max_left _ _).trans (high.trans (Real.log_le_self (Nat.cast_nonneg n)))))
      exact (after_superquadratic hc ha (gr n h5 _ h) high h).trans
        (Nat.le_mul_of_pos_left _ (growthOverhead_one c α))
    exact (below_growth np low h).trans (Nat.le_mul_of_pos_right _ (pow_pos np _))
  simpa only [Set.coe_toFinset] using e

end Babai
