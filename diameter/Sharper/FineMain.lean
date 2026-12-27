import FineAt
import FinePromotion
import PairStart
import DirectVolume
import OrderBarrier

/-! The shorter power interval gives a uniform result and an order test. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt Babai.Alt.Decoder
namespace Diameter250.Faster.Independent.FineMain
open OrderBarrier

theorem witness_bound : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(24/100:ℝ) ≤ R → OrderPromotion.Witness S R →
    diam S ≤ (n:ℝ)^(899910/100000:ℝ)*R := by
  filter_upwards [eventually_room, UniversalStart.main, FinePromotion.promote,
    FineAt.start_at DirectVolume.exit] with n hn init promote account
  intro S R gen lo initial
  have hR := (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 24/100)).trans lo
  rcases le_or_gt (diam S) ((n:ℝ)^5) with done|hardCase
  · rw [← rpow_natCast] at done
    exact done.trans ((rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hR))
  have first : (n:ℝ)^(185/100:ℝ) ≤ (n:ℝ)^(161/100:ℝ)*R := by
    rw [show (185:ℝ)/100 = 161/100 + 24/100 by norm_num,Real.rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  have unit := (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 185/100)).trans first
  have out := account gen unit ((init gen hardCase).radius first)
    (promote (zero_le_one.trans hR) gen initial)
  rwa [← mul_assoc,← rpow_add hn.pos,show (738910:ℝ)/100000+161/100 = 899910/100000 by norm_num] at out

theorem general : RealBound (1076160/100000) := by
  apply uniform_real (by norm_num)
  have earlier := PairStart.ordinary
  filter_upwards [eventually_room,earlier,witness_bound] with n hn initial bound
  intro S gen
  rcases le_or_gt (diam S) ((n:ℝ)^(8583/1000:ℝ)) with done|hard
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have wit := initial gen hard
  have h := bound gen (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) wit
  rwa [← rpow_add hn.pos,show (899910:ℝ)/100000+17625/10000 = 1076160/100000 by norm_num] at h

theorem remaining : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(24/100:ℝ) ≤ R →
    (n:ℝ)^(899910/100000:ℝ)*R < diam S →
    (∀ g ∈ ball S R, Regular g) ∧ Tight S ((n:ℝ)^(264510/100000:ℝ)*R) ∧
    volume S ((n:ℝ)^(228200/100000:ℝ)*R) < (n:ℝ)^(2/1000:ℝ) := by
  filter_upwards [eventually_room,eventually_log ((2:ℝ)^30000),witness_bound,
    UniversalStart.main,DirectVolume.exit,FastFixed.exit] with n hn big bound init mid fixer
  intro S R gen lo bad
  have hR := (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 24/100)).trans lo
  have low (x : ℝ) (hx : 185/100 ≤ x) : (n:ℝ)^(185/100:ℝ) ≤ (n:ℝ)^x*R :=
    (rpow_le_rpow_of_exponent_le hn.one.le hx).trans (le_mul_of_one_le_right (by positivity) hR)
  have huge : (n:ℝ)^5 < diam S := by
    rw [← Real.rpow_natCast]
    apply lt_of_le_of_lt _ bad
    exact (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hR)
  have startLaw := init gen huge
  have unit : 1 ≤ (n:ℝ)^(185/100:ℝ) := one_le_rpow hn.one.le (by norm_num)
  have sep : Tight S ((n:ℝ)^(264510/100000:ℝ)*R) := by
    by_contra h
    have e := low (264510/100000) (by norm_num)
    have r := fixer gen (unit.trans e) (startLaw.radius e) h
    rw [← mul_assoc, ← rpow_add hn.pos,show (6354:ℝ)/1000+264510/100000 =
      899910/100000 by norm_num] at r
    exact bad.not_ge r
  refine ⟨?_,sep,?_⟩
  · intro g hg
    have ord : orderOf g ≤ n^3 := le_of_not_gt fun h => bad.not_ge (bound gen lo ⟨g,hg,h⟩)
    apply PeriodMass.bound hn big ord
    intro d _ hd ne
    have size : (d:ℝ) ≤ (n:ℝ)^(264510/100000:ℝ) :=
      (Nat.cast_le.mpr hd).trans ((rpow_one (n:ℝ)).symm.le.trans
        (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
    have r0 := zero_le_one.trans hR
    exact sep _ (ball_mono (mul_le_mul_of_nonneg_right size r0) (mem_ball_pow r0 hg)) ne
  · apply lt_of_not_ge
    intro h
    have e := low (228200/100000) (by norm_num)
    have r := mid gen (unit.trans e) (startLaw.radius e) h
    rw [← mul_assoc, ← rpow_add hn.pos,show (67171:ℝ)/10000+228200/100000 =
      899910/100000 by norm_num] at r
    exact bad.not_ge r

theorem short_word : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(24/100:ℝ) ≤ R →
    (∃ g ∈ ball S R, n < orderOf g) →
    diam S ≤ (n:ℝ)^(899910/100000:ℝ)*R := by
  filter_upwards [remaining] with n stable
  rintro S R gen hr ⟨g,hg,ord⟩
  exact le_of_not_gt fun hard => ord.not_ge ((stable gen hr hard).1 g hg).2

theorem all_radii : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (∃ g ∈ ball S R, n < orderOf g) →
    diam S ≤ (n:ℝ)^(899910/100000:ℝ) * max ((n:ℝ)^(24/100:ℝ)) R := by
  filter_upwards [short_word] with n bound
  rintro S R gen ⟨g,hg,ord⟩
  exact bound gen (le_max_left _ _) ⟨g,ball_mono (le_max_right _ _) hg,ord⟩

theorem below_ten : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (∃ g ∈ ball S n, n < orderOf g) →
    diam S ≤ (n:ℝ)^(999910/100000:ℝ) := by
  filter_upwards [eventually_room,short_word] with n hn bound
  intro S gen witness
  rw [show (n:ℝ) = (n:ℝ)^(100000/100000:ℝ) by norm_num] at witness
  have out := bound gen (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) witness
  rwa [← rpow_add hn.pos, show (899910:ℝ)/100000+100000/100000 = 999910/100000 by norm_num] at out

end Diameter250.Faster.Independent.FineMain
end
