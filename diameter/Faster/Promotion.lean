import Thirteen.Account
import Thirteen.Cancel
import Thirteen.Divisor
import Faster.Train
import Faster.LongList
import Faster.Upgrade

/-! Promotion when the volume grows slowly and all short nonidentity
words have few fixed points. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster
open Diameter250.XIII

def PromotionFast (n : ℕ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    Level S ((n:ℝ)^(231/100:ℝ)) (start n) →
    ∀ {r : ℝ} {k : ℕ}, (n:ℝ)^(2001/1000:ℝ)*(n:ℝ)^(231/100:ℝ) ≤ r →
      start n ≤ k → Level S r k → Separated804 S (14*stage r 176) →
      volume S r < (n:ℝ)^(199/100000:ℝ) → Calm S r →
      Level S (290000*r) ⌊(1145/1000:ℝ)*k⌋₊


theorem promote : ∀ᶠ n : ℕ in atTop, PromotionFast n := by
  filter_upwards [eventually_room, eventually_log (exp (10^8)), eventually_log ((2:ℝ)^30000)]
    with n hn en large
  intro S _ initial r k paid hk lev sep small slow
  have hR : 0 ≤ (n:ℝ)^(231/100:ℝ) := (rpow_pos_of_pos hn.pos _).le
  have hr : 0 ≤ r := (mul_nonneg (rpow_pos_of_pos hn.pos _).le hR).trans paid
  have tight : Tight S (14*stage r 176) := sep
  have nearby : Tight S (100*r) := by
    apply tight.mono
    have a := stage_mono hr (by decide : 5 ≤ 176)
    have b : 38*r ≤ stage r 5 :=
      mul_le_mul_of_nonneg_right (by norm_num : (38:ℝ) ≤ (2078/1000:ℝ)^5) hr
    linarith only [a,b,hr]
  have sk : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ) :=
    (lev.size.trans small.le).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  obtain ⟨u,b,m,hu,g,f,pw⟩ := short_family hn hR initial
  -- The tests use u, while the list estimate uses the balanced power u^b.
  have powers : ShortPowers S r u (n^2) := by
    intro a _ ha
    have cap := ha.trans (Cover.sq_le_cap (by have := hn.size; omega))
    rw [Cover.capN, Nat.le_floor_iff (by positivity)] at cap
    exact ball_mono ((mul_le_mul_of_nonneg_right cap hR).trans paid) (mem_ball_pow hR hu)
  obtain ⟨d,peak,many⟩ := peak13 hn u
  have base := lev.restrict hk
  obtain ⟨fc⟩ := forecast_fast hn hr base.size (stage_record hr slow) peak many powers
    (fun D => long_list g f hn en hr (pw.mono paid) base tight slow D peak.pos peak.top)
    (divisor13 large peak.pos peak.top)
  exact upgrade hn hk sk hr many fc nearby lev

end Diameter250.Faster
