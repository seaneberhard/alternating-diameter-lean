import IterateAt
import EdgePromotion
import OrderBarrier

/-! The shorter power interval gives a uniform result and an order test. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt Babai.Alt.Decoder
namespace Diameter250.Faster.Independent.EdgeMain
open OrderBarrier

theorem witness_bound : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(24/100:ℝ) ≤ R → OrderPromotion.Witness S R →
    diam S ≤ (n:ℝ)^(904348/100000:ℝ)*R := by
  filter_upwards [eventually_room, UniversalStart.main, EdgePromotion.promote,
    IterateAt.start_at] with n hn init promote account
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
  rwa [← mul_assoc,← rpow_add hn.pos,show (743348:ℝ)/100000+161/100 = 904348/100000 by norm_num] at out

theorem general : RealBound (1083813/100000) := by
  apply uniform_real (by norm_num)
  have earlier := ReachOpen.opening_for (e:=17695/100000) (v:=179465/100000)
    (by norm_num) (by norm_num) FineReach.short_ramp
  filter_upwards [eventually_room,earlier,witness_bound] with n hn initial bound
  intro S gen
  rcases le_or_gt (diam S) ((n:ℝ)^(108/10:ℝ)) with done|hard
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have wit := OrderPromotion.from_reach hn (initial gen hard)
  have h := bound gen (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) wit
  rwa [← rpow_add hn.pos,show (904348:ℝ)/100000+179465/100000 = 1083813/100000 by norm_num] at h

theorem remaining : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(24/100:ℝ) ≤ R →
    (n:ℝ)^(904348/100000:ℝ)*R < diam S →
    (∀ g ∈ ball S R, Regular g) ∧ Tight S ((n:ℝ)^(231048/100000:ℝ)*R) ∧
    volume S ((n:ℝ)^(231448/100000:ℝ)*R) < (n:ℝ)^(199/100000:ℝ) := by
  filter_upwards [eventually_room,eventually_log ((2:ℝ)^30000),witness_bound,
    UniversalStart.main,LowMid.mid_exit,LowFixed.fixed_exit] with n hn big bound init mid fixer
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
  have sep : Tight S ((n:ℝ)^(231048/100000:ℝ)*R) := by
    by_contra h
    have e := low (231048/100000) (by norm_num)
    have r := fixer gen (unit.trans e) (startLaw.radius e) h
    rw [← mul_assoc, ← rpow_add hn.pos,show (6733:ℝ)/1000+231048/100000 =
      904348/100000 by norm_num] at r
    exact bad.not_ge r
  refine ⟨?_,sep,?_⟩
  · intro g hg
    have ord : orderOf g ≤ n^3 := le_of_not_gt fun h => bad.not_ge (bound gen lo ⟨g,hg,h⟩)
    apply PeriodMass.bound hn big ord
    intro d _ hd ne
    have size : (d:ℝ) ≤ (n:ℝ)^(231048/100000:ℝ) :=
      (Nat.cast_le.mpr hd).trans ((rpow_one (n:ℝ)).symm.le.trans
        (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
    have r0 := zero_le_one.trans hR
    exact sep _ (ball_mono (mul_le_mul_of_nonneg_right size r0) (mem_ball_pow r0 hg)) ne
  · apply lt_of_not_ge
    intro h
    have e := low (231448/100000) (by norm_num)
    have r := mid gen (unit.trans e) (startLaw.radius e) h
    rw [← mul_assoc, ← rpow_add hn.pos,show (6729:ℝ)/1000+231448/100000 =
      904348/100000 by norm_num] at r
    exact bad.not_ge r

theorem short_word : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(24/100:ℝ) ≤ R →
    (∃ g ∈ ball S R, n < orderOf g) →
    diam S ≤ (n:ℝ)^(904348/100000:ℝ)*R := by
  filter_upwards [remaining] with n stable
  rintro S R gen hr ⟨g,hg,ord⟩
  exact le_of_not_gt fun hard => ord.not_ge ((stable gen hr hard).1 g hg).2

theorem all_radii : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (∃ g ∈ ball S R, n < orderOf g) →
    diam S ≤ (n:ℝ)^(904348/100000:ℝ) * max ((n:ℝ)^(24/100:ℝ)) R := by
  filter_upwards [short_word] with n bound
  rintro S R gen ⟨g,hg,ord⟩
  exact bound gen (le_max_left _ _) ⟨g,ball_mono (le_max_right _ _) hg,ord⟩

theorem below_ten : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (∃ g ∈ ball S ((n:ℝ)^(9565/10000:ℝ)), n < orderOf g) →
    diam S ≤ (n:ℝ)^(999998/100000:ℝ) := by
  filter_upwards [eventually_room,short_word] with n hn bound
  intro S gen witness
  have out := bound gen (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) witness
  rwa [← rpow_add hn.pos, show (904348:ℝ)/100000+9565/10000 = 999998/100000 by norm_num] at out

end Diameter250.Faster.Independent.EdgeMain
end
