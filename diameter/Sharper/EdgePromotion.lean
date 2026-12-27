import EdgeChoice
import EdgeList
import EdgeRead
import TrimForecast

/-! Both tests now fit the same interval of powers. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Diameter250.Code
namespace Diameter250.Faster.Independent.EdgePromotion
open Diameter250.XIII EdgeSetup

def Promotes (n : ℕ) (R : ℝ) : Prop :=
  ∀ {S : Finset (A n)}, Subgroup.closure (S : Set (A n)) = ⊤ →
    OrderPromotion.Witness S R →
    ∀ {r : ℝ} {k : ℕ}, (n:ℝ)^(161/100:ℝ)*R ≤ r →
      start n ≤ k → Level S r k → Separated804 S (14*stage r 219) →
      volume S r < (n:ℝ)^(199/100000:ℝ) → Calm S r →
      Level S (142000*r) ⌊(1145/1000:ℝ)*k⌋₊

theorem promote : ∀ᶠ n : ℕ in atTop, ∀ {R : ℝ}, 0 ≤ R → Promotes n R := by
  filter_upwards [eventually_room, EdgeChoice.choices, eventually_log ((2:ℝ)^30000)]
    with n hn en large
  intro R hR S _ initial r k paid hk lev sep small slow
  have hr : 0 ≤ r := (mul_nonneg (rpow_pos_of_pos hn.pos _).le hR).trans paid
  have tight : Tight S (14*stage r 219) := sep
  have nearby : Tight S (100*r) := tight.mono (stage_local hr)
  have sk : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ) :=
    (lev.size.trans small.le).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  obtain ⟨u,b,m,hu,g,f,pw,mm,upper⟩ := EdgeWitness.short_family hn hR initial paid
    (nearby.mono (by linarith only [hr]))
  have h : Data n m := ⟨hn,f.root_le,mm⟩
  have ch : ∀ {μ : Babai.Law (ball S r)}, Mask μ → EdgeList.Certificate μ (u^b) m := by
    intro μ law
    rcases en g f h le_rfl with ⟨good,heavy⟩ | ⟨good,heavy⟩
    · refine ⟨_,lightCap n m (span n m true),thresholdCount n m true,good,?_⟩
      intro U c d v x hc ha hb hv hx
      have less : cost n ≤ charge n :=
        rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
      have prob := one_div_le_one_div_of_le (cost_pos hn) less
      rw [one_div,one_div] at prob
      exact prob.trans ((h.draw law).decode f hc ha hb hv heavy hx)
    refine ⟨_,width n m,fullQ (u^b) m,good,?_⟩
    intro U c d v x hc ha hb hv hx
    exact EdgeRead.decode h law f hc ha hb hv heavy hx
  let N := ⌊(n:ℝ)^(161/100:ℝ)⌋₊
  have np : 0 < N := Nat.floor_pos.mpr (one_le_rpow hn.one.le (by norm_num))
  have powers : ShortPowers S r u N := by
    intro a _ ha
    have cost := (Nat.le_floor_iff (by positivity : 0 ≤ (n:ℝ)^(161/100:ℝ))).mp ha
    exact ball_mono ((mul_le_mul_of_nonneg_right cost hR).trans paid) (mem_ball_pow hR hu)
  obtain ⟨d,peak,many⟩ := peak13 hn u
  have base := lev.restrict hk
  obtain ⟨fc⟩ := TrimForecast.forecast_fast hn hr base.size (stage_record hr slow) peak many powers
    np (TrimPalette.lcm_bound g f hn mm)
    (fun D => EdgeList.long_list f hn upper ch hr pw base tight slow D peak.pos peak.top)
    (divisor13 large peak.pos peak.top)
  exact narrow_upgrade hn hk sk hr many fc nearby lev

end Diameter250.Faster.Independent.EdgePromotion
end
