import OrderAccount
import PeriodMass

/-! The case of small order. Fixed-point separation on the larger ball
controls every proper period on the original ball. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt Babai.Alt.Decoder
namespace Diameter250.Faster.Independent.OrderBarrier

def Regular {n : ℕ} (g : A n) : Prop :=
  ((univ.filter fun x => period g x ≠ orderOf g).card : ℝ) ≤ (n:ℝ)^(806/1000:ℝ) ∧
    orderOf g ≤ n

theorem remaining : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ R →
    (n:ℝ)^(943448/100000:ℝ)*R < diam S →
    (∀ g ∈ ball S R, Regular g) ∧ Tight S ((n:ℝ)^(270148/100000:ℝ)*R) ∧
    volume S ((n:ℝ)^(270548/100000:ℝ)*R) < (n:ℝ)^(199/100000:ℝ) := by
  filter_upwards [eventually_room,eventually_log ((2:ℝ)^30000),OrderAccount.witness_bound,
    UniversalStart.main,LowMid.mid_exit,LowFixed.fixed_exit] with n hn big bound init mid fixer
  intro S R gen hR bad
  have low (x : ℝ) (hx : 185/100 ≤ x) : (n:ℝ)^(185/100:ℝ) ≤ (n:ℝ)^x*R :=
    (rpow_le_rpow_of_exponent_le hn.one.le hx).trans (le_mul_of_one_le_right (by positivity) hR)
  have huge : (n:ℝ)^5 < diam S := by
    rw [← Real.rpow_natCast]
    apply lt_of_le_of_lt _ bad
    exact (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hR)
  have startLaw := init gen huge
  have unit : 1 ≤ (n:ℝ)^(185/100:ℝ) := one_le_rpow hn.one.le (by norm_num)
  have sep : Tight S ((n:ℝ)^(270148/100000:ℝ)*R) := by
    by_contra h
    have e := low (270148/100000) (by norm_num)
    have r := fixer gen (unit.trans e) (startLaw.radius e) h
    rw [← mul_assoc, ← rpow_add hn.pos,show (6733:ℝ)/1000+270148/100000 =
      943448/100000 by norm_num] at r
    exact bad.not_ge r
  refine ⟨?_,sep,?_⟩
  · intro g hg
    have ord : orderOf g ≤ n^3 := le_of_not_gt fun h => bad.not_ge (bound gen hR ⟨g,hg,h⟩)
    apply PeriodMass.bound hn big ord
    intro d _ hd ne
    have size : (d:ℝ) ≤ (n:ℝ)^(270148/100000:ℝ) :=
      (Nat.cast_le.mpr hd).trans ((rpow_one (n:ℝ)).symm.le.trans
        (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
    have r0 := zero_le_one.trans hR
    exact sep _ (ball_mono (mul_le_mul_of_nonneg_right size r0) (mem_ball_pow r0 hg)) ne
  · apply lt_of_not_ge
    intro h
    have e := low (270548/100000) (by norm_num)
    have r := mid gen (unit.trans e) (startLaw.radius e) h
    rw [← mul_assoc, ← rpow_add hn.pos,show (6729:ℝ)/1000+270548/100000 =
      943448/100000 by norm_num] at r
    exact bad.not_ge r

theorem short_word : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → 1 ≤ R →
    (∃ g ∈ ball S R, n < orderOf g) →
    diam S ≤ (n:ℝ)^(943448/100000:ℝ)*R := by
  filter_upwards [remaining] with n stable
  rintro S R gen hr ⟨g,hg,ord⟩
  exact le_of_not_gt fun hard => ord.not_ge ((stable gen hr hard).1 g hg).2

end Diameter250.Faster.Independent.OrderBarrier
end
