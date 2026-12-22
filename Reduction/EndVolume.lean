import Reduction.EndSchedule
import Reduction.EndFull
import Reduction.EndLists

/-! A volume-only version of Proposition 15.1 of the 15 December reading draft.
The fixed-word route is independent of the large-volume exit. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Endgame
open Overlap
variable {n k K m : ℕ} {S : Finset (A n)} {g : A n} {R r C D δ : ℝ}

/-- Sean Eberhard's fixed-word argument may give the entire group.
In either event we obtain the same volume conclusion. -/
theorem stopped (hn : Large n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (lev : Level S r (start n)) (tiny : δ ≤ 1/10000)
    (stop : (n:ℝ)^δ ≤ volume S r ∨ ¬ Separated S (36*r)) :
    (n:ℝ)^δ ≤ volume S ((n:ℝ)^41*r) := by
  have hr0 := zero_le_one.trans hr
  have hn36 : 36 ≤ (n:ℝ) := by exact_mod_cast (show 36 ≤ n by have := hn.size; omega)
  have up : r ≤ 36*r := by linarith
  have last : (n:ℝ)^40*(36*r) ≤ (n:ℝ)^41*r := by
    rw [pow_succ (n:ℝ) 40, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn36 hr0) (by positivity)
  rcases stop with high|bad
  · exact high.trans (volume_le (ball_mono (le_mul_of_one_le_left hr0 (one_le_pow₀ hn.one.le))))
  rcases fixed_volume hn gen (hr.trans up) (lev.radius up) bad with full|many
  · exact full_volume hn gen (by linarith) (full.trans last)
  refine (rpow_le_rpow_of_exponent_le hn.one.le
    (by linarith : δ ≤ 1/1000)).trans (many.trans (volume_le (ball_mono ?_)))
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn.one.le (by decide : 30 ≤ 40))
    (by linarith : 0 ≤ 36*r)) last

def total (K : ℕ) (C D : ℝ) : ℝ :=
  41 + (Babai.Radius.cost (ratio D) (max 36 C) + ((K+10:ℕ):ℝ))

theorem at_degree (hn : Large n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ R) (level : Level S R (start n)) (hK : 10^12 ≤ K)
    (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (hc : 1 ≤ C) (hd : 0 < D)
    (tiny : δ ≤ 1/10000) (db : Doubles C D δ S) :
    (n:ℝ)^δ ≤ volume S ((n:ℝ)^(total K C D)*R) := by
  have hr0 := zero_le_one.trans hr
  have init : R ≤ (n:ℝ)^(K+10)*R :=
    le_mul_of_one_le_left hr0 (one_le_pow₀ hn.one.le)
  obtain ⟨g,c⟩ := setup_lists hK (by have := hn.size; omega : 0 < n) hL hr0 level
  obtain ⟨s,hs,stop,cost⟩ := iterate_until hn (hr.trans init) (level.radius init)
    hc hd (by linarith : δ ≤ 1/4) c db
  have up := init.trans hs
  have bound := stopped hn gen (hr.trans up) (level.radius up) tiny stop
  refine bound.trans (volume_le (ball_mono ?_))
  unfold total
  rw [rpow_add hn.pos,rpow_add hn.pos,rpow_natCast,show (n:ℝ)^(41:ℝ) = (n:ℝ)^41 by norm_cast]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left cost (by positivity)

/-- One exit, at a polynomial multiple of the original radius. -/
theorem prop15_1_volume :
    ∃ (δ b : ℝ) (N : ℕ), 0 < δ ∧ δ ≤ 1/4 ∧ 0 ≤ b ∧
      ∀ n ≥ N, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
        ∀ R ≥ (1:ℝ), Level S R (start n) → (n:ℝ)^δ ≤ volume S ((n:ℝ)^b*R) := by
  obtain ⟨C,D,δ,N,hc,hd,hδ,run⟩ :=
    Agreement.doubling_gap (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  obtain ⟨N',ready⟩ := eventually_large
  let K : ℕ := 10^12
  let ε := min δ (1/10000)
  have tiny : ε ≤ 1/10000 := min_le_right _ _
  have cost := Babai.Radius.cost_nonneg (hc.le.trans (le_max_right 36 C)) (ratio_bounds hd).1
  refine ⟨ε,total K C D,max N N',lt_min hδ (by norm_num),by linarith,
    by unfold total; positivity,?_⟩
  intro n large S gen R hr level
  obtain ⟨hn0,hn1⟩ := max_le_iff.mp large
  have hn := ready n hn1
  have hL : 8*((K:ℝ)+10) ≤ log (n:ℝ) := by
    apply le_trans _ hn.log
    norm_num [K]
  refine at_degree hn gen hr level le_rfl hL hc.le hd tiny ?_
  intro k r g hr0 hk small lists lev gap
  exact run hn0 hr0 hk (small.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (min_le_left _ _))) lists lev gap

end Babai.Alt.Endgame
end
