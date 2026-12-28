import Six.CycleTheorem
import FineMain

/-!
# The diameter estimate using powers up to n

Paper.tex, lines 51–56 and 211–215. The initial radius is nR.
Adapted from Sharper/FineMain.lean at af8021f.
-/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
open Diameter250 Diameter250.XIII Diameter250.Faster Diameter250.Faster.Independent
namespace Six.CycleMain

theorem promote {n : ℕ} {R : ℝ} {S : Finset (A n)} (hn : Room n)
    (large : (2:ℝ)^30000 ≤ log (n:ℝ)) (hR : 0 ≤ R) (wit : OrderPromotion.Witness S R) :
    FineAt.CanPromote S ((n:ℝ)*R) := by
  obtain ⟨u,hu,ho⟩ := wit
  intro r k paid hk base lev sep small slow
  have hr : 0 ≤ r := (mul_nonneg (Nat.cast_nonneg _) hR).trans paid
  have tight : Tight S (14*stage r 219) := sep
  obtain ⟨_,_,many,⟨fc⟩⟩ := CycleTheorem.forecast hn large hR paid hu ho base tight slow
  exact fine_upgrade hn hk (lev.size.trans small.le) hr many fc (tight.mono (stage_local hr)) lev

theorem witness_bound : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(85/100:ℝ) ≤ R → OrderPromotion.Witness S R →
    diam S ≤ (n:ℝ)^(838910/100000:ℝ)*R := by
  filter_upwards [eventually_room, UniversalStart.main, eventually_log ((2:ℝ)^30000),
    FineAt.start_at DirectVolume.exit] with n hn init large account
  intro S R gen lo initial
  have hR := (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 85/100)).trans lo
  rcases le_or_gt (diam S) ((n:ℝ)^5) with done|hardCase
  · rw [← rpow_natCast] at done
    exact done.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hR))
  have first : (n:ℝ)^(185/100:ℝ) ≤ (n:ℝ)*R := by
    rw [show (185:ℝ)/100 = 1 + 85/100 by norm_num,Real.rpow_add hn.pos,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  have unit := (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 185/100)).trans first
  have out := account gen unit ((init gen hardCase).radius first)
    (promote hn large (zero_le_one.trans hR) initial)
  rwa [← mul_assoc,← rpow_add_one hn.pos.ne',show (738910:ℝ)/100000+1 = 838910/100000 by norm_num] at out

theorem powerprop : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (∃ u ∈ ball S ((n:ℝ)^(14895/10000:ℝ)), n^3 < orderOf u) →
    diam S ≤ (n:ℝ)^(987860/100000:ℝ) := by
  filter_upwards [eventually_room,witness_bound] with n hn bound
  intro S gen wit
  have h := bound (R:=(n:ℝ)^(14895/10000:ℝ)) gen
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) wit
  rwa [← rpow_add hn.pos,show (838910:ℝ)/100000+14895/10000 = 987860/100000 by norm_num] at h

theorem general : RealBound (1015160/100000) := by
  apply uniform_real (by norm_num)
  have earlier := PairStart.ordinary
  filter_upwards [eventually_room,earlier,witness_bound] with n hn initial bound
  intro S gen
  rcases le_or_gt (diam S) ((n:ℝ)^(8583/1000:ℝ)) with done|hard
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have wit := initial gen hard
  have h := bound gen (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) wit
  rwa [← rpow_add hn.pos,show (838910:ℝ)/100000+17625/10000 = 1015160/100000 by norm_num] at h

end Six.CycleMain
end
