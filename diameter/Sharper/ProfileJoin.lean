import ProfileFinish
import ProfileSize
import VariableWalk

/-!
The volume profile criterion with separate costs for the ball and the opening
law. For a profile point x in Section 6 take b = x, a = x - 3/10000 and
c = 2 + 2*x + 4/1000. The threshold for n is independent of the generating
set and of both radii.
-/

noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ProfileJoin

theorem start {a b c : ℝ} (ha : 1/10 ≤ a) (gap : 3/10000 ≤ b-a) (hb : b < 1)
    (hc : c ≤ 399/100) (pay : 2*c+b+20073/10000*log (1/a) ≤ 89995/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R r : ℝ},
      NeedsMixing S → 0 ≤ R → 0 ≤ r → 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) →
      R+r ≤ (n:ℝ)^c → (n:ℝ)^b ≤ volume S R → Level S r 600000 → StartFive S := by
  have hab : a < b := by linarith only [gap]
  filter_upwards [ProfileFinish.eventually_start ha hab hb hc pay,
    ProfileSize.sizes gap ha hb (le_refl 600000), VariableWalk.of_level] with n finish size walk
  intro S R r move hR hr len cost vol level
  obtain ⟨kn,kt,tu,third,ratio,fibre⟩ := size
  apply finish (R:=R) (r:=r) cost
  rw [show -(3/20000:ℝ) = -15/100000 by norm_num] at ratio
  exact walk (le_refl 600000) kn kt tu third hR hr len move (fibre S R vol) ratio level

end Diameter250.Faster.Independent.ProfileJoin
end
