import Residual.Auxiliary

/-!
# Uniform tests after the ordinary climb

The estimates below use the same vector for the order bound, fixed point
bounds and two volume bounds. Shorter radii use the auxiliary permutation only
after reaching a sufficient height.
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
namespace Residual
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}


theorem closeTest : LateTest.{v} 1.11 0.533 0.467 4.2978 := by
  refine afterFixed (y:=0.0659) (z:=1.7578) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  refine delayed (M:=2.1754) Check.high1000 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num)
  have lg : log ((0.1:ℝ)/0.0659) ≤ 0.417033 := by
    refine le_trans (Check.logSound (u:=417033000000) (a:=100000) (b:=65900) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  linarith only [lg]

theorem squareTest : LateTest.{v} 1.11 0.519 0 4.2978 := by
  refine afterFixed (y:=0.03795) (z:=1.2143) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  refine delayed (M:=2.1838) Check.high1000 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num)
  have lg : log ((0.1:ℝ)/0.03795) ≤ 0.968902 := by
    refine le_trans (Check.logSound (u:=968902000000) (a:=100000) (b:=37950) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  linarith only [lg]

theorem wideTest : LateTest.{v} 1.285 0.541 0.459 4.2978 := by
  refine afterFixed (y:=0.0819) (z:=1.9685) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  refine delayed (M:=2.1687) Check.high1000 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num)
  have lg : log ((0.1:ℝ)/0.0819) ≤ 0.199672 := by
    refine le_trans (Check.logSound (u:=199672000000) (a:=100000) (b:=81900) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  linarith only [lg]

theorem farTest : Direct.{v} 0 1.75 0.805 0.195 4.2978 := by
  have lg : log ((1:ℝ)/0.28) ≤ 1.27297 := by
    refine le_trans (Check.logSound (u:=1272970000000) (a:=1000000) (b:=280000) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  refine simpleDirect (y:=0.28) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) ?_
  linarith only [lg]

theorem countAt (gap : x < y) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^y ≤ log (m:ℝ) →
    (n:ℝ)^(6*(n:ℝ)^x) ≤ (m:ℝ) := by
  filter_upwards [polylog (sub_pos.mpr gap) 6 1,eventually_gt_atTop 0] with n cheap h
  intro m count
  have pos : 0 < (n:ℝ) := by exact_mod_cast h
  have mp : 0 < (m:ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _),log_zero] at count
    exact (not_le_of_gt (by positivity)) count
  rw [pow_one] at cheap
  apply (log_le_log_iff (by positivity) mp).mp
  rw [log_rpow pos]
  apply le_trans _ count
  have aux := mul_le_mul_of_nonneg_right cheap (by positivity : 0 ≤ (n:ℝ)^x)
  rw [← rpow_add pos,sub_add_cancel] at aux
  convert aux using 1
  ring

theorem zoneTest (lo : 1.11 ≤ s) (base : 0.024 ≤ x) (top : x ≤ 0.49)
    (gap : x < y) (price : s+(x/2+0.000001)-log x < 4.2978) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L},
      L ≤ alternatingGroup (Fin n) → ¬Goal ρ ξ 4.2978 →
      Ready p (ρ.gauge ξ) ((n:ℝ)^(1.11:ℝ)) →
      log ((Centres.zone ρ ξ ((n:ℝ)^s)).card:ℝ) < (n:ℝ)^y := by
  filter_upwards [Start.firstVolume.{v} (show (0.49:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<0.000002 by norm_num),countAt gap,eventually_ge_atTop 1] with n start count h
  intro L E _ _ ρ ξ p even bad ready
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  by_contra! rich
  have out := start ρ ξ even (priceRaise (b:=s) np ready lo) (by linarith : 0 ≤ x)
    top (count _ rich)
  apply bad
  apply finishAt (s:=s) (M:=x/2+0.000001-log x) _ np (by linarith)
  apply ordinaryEnd (M:=x/2+0.000001) np (capPos (zero_lt_one.trans_le np) _).le _
    base (by linarith) (by linarith) (by linarith)
  rw [show x+0.000002=2*(x/2+0.000001) by ring] at out
  exact out

theorem innerStop : Stop.{v} 1.148001 0.036 4.2978 := by
  refine delayed (M:=2.18) Check.high1000 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num)
  have lg : log ((0.1:ℝ)/0.036) ≤ 1.021652 := by
    refine le_trans (Check.logSound (u:=1021652000000) (a:=100000) (b:=36000) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  linarith only [lg]

theorem innerBound :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L} {g : L},
      Aid ρ ξ p g → ¬Goal ρ ξ 4.2978 →
      log ((Centres.zone ρ ξ ((n:ℝ)^(1.13:ℝ))).card:ℝ) < (n:ℝ)^(0.037:ℝ) := by
  filter_upwards [Start.firstVolume.{v} (show (0.49:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<0.000002 by norm_num),countAt (show (0.036:ℝ)<0.037 by norm_num),
    innerStop.{v},eventually_ge_atTop 1] with n start count last h
  intro L E _ _ ρ ξ p g a bad
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  by_contra! rich
  have out := start ρ ξ a.even (priceRaise (b:=1.13) np a.ready (by norm_num))
    (by norm_num : (0:ℝ) ≤ 0.036) (by norm_num) (count _ rich)
  apply bad
  apply last a
  rw [show (1.148001:ℝ)=1.13+(0.036/2+0.000001) by norm_num,
    ←capAdd (zero_lt_one.trans_le np),pay,show 2*((0.036:ℝ)/2+0.000001)=0.036+0.000002 by norm_num]
  exact out

theorem outerPrice : (1.84:ℝ)+(0.099/2+0.000001)-log 0.099 < 4.2978 := by
  have lg : log ((1:ℝ)/0.099) ≤ 2.31264 := by
    refine le_trans (Check.logSound (u:=2312640000000) (a:=1000000) (b:=99000) (by decide +kernel)
      (by decide) (by norm_num) (by norm_num)) ?_
    norm_num [Tables.scaled,Tables.units]
  rw [one_div,log_inv] at lg
  linarith only [lg]

structure Basic (ρ : Acting L E) (ξ : E) : Prop where
  close : ∀ g : L, (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.11:ℝ) → g ≠ 1 →
    F g < (n:ℝ)^(0.533:ℝ)
  square : ∀ g : L, (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.11:ℝ) → g*g ≠ 1 →
    F g < (n:ℝ)^(0.519:ℝ)
  wide : ∀ g : L, (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.285:ℝ) → g ≠ 1 →
    F g < (n:ℝ)^(0.541:ℝ)
  far : ∀ g : L, (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.75:ℝ) → g ≠ 1 →
    F g < (n:ℝ)^(0.805:ℝ)
  inner : log ((Centres.zone ρ ξ ((n:ℝ)^(1.13:ℝ))).card:ℝ) < (n:ℝ)^(0.037:ℝ)
  outer : log ((Centres.zone ρ ξ ((n:ℝ)^(1.84:ℝ))).card:ℝ) < (n:ℝ)^(0.10:ℝ)

theorem allFixed (no : ¬Signal D ((n:ℝ)^s) α (1-α))
    (a : D.dist g ≤ (n:ℝ)^s) (ng : g ≠ 1) : F g < (n:ℝ)^α :=
  lt_of_not_ge fun h => no ⟨g,a.trans (le_mul_of_one_le_left (by positivity)
    (by norm_num)),ng,.inl ⟨h,.inr le_rfl⟩⟩

theorem basic :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L},
      L ≤ alternatingGroup (Fin n) → ¬Goal ρ ξ 4.2978 →
      (∃ g, Aid ρ ξ p g) → Basic ρ ξ := by
  filter_upwards [closeTest.{v},squareTest.{v},wideTest.{v},farTest.{v},
    innerBound.{v},
    zoneTest.{v} (s:=1.84) (x:=0.099) (y:=0.10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) outerPrice, eventually_ge_atTop 1] with n clo sqr wide far inn out h
  intro L E _ _ ρ ξ p even bad aux
  obtain ⟨g,a⟩ := aux
  have ready := a.ready
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast h
  refine ⟨fun g => allFixed ?_,fun g => fewFixed ?_,fun g => allFixed ?_,fun g => allFixed ?_,
    inn a bad,out even bad ready⟩
  · rw [show (1:ℝ)-0.533=0.467 by norm_num]
    exact fun sig => bad (clo a sig)
  · exact fun sig => bad (sqr a sig)
  · rw [show (1:ℝ)-0.541=0.459 by norm_num]
    exact fun sig => bad (wide a sig)
  · rw [show (1:ℝ)-0.805=0.195 by norm_num]
    exact fun sig => bad (far even (priceRaise np ready (by norm_num)) (.inl rfl) sig)

end Residual
end Chain
end Ten.Passage
end
#print axioms Ten.Passage.Chain.Residual.basic
