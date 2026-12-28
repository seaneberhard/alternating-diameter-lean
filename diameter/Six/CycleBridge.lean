import Six.CycleLong
import Six.CycleForecast
import Thirteen.Divisor

/-!
# Forecast from one interval of n powers

Paper.tex, lines 47–214 and 3244. Separation for differences can use the
larger fixed-point threshold. The original powers themselves still use .804.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
open Diameter250 Diameter250.XIII Diameter250.Faster
open Six.CycleList Six.CycleStart Six.CycleLong
namespace Six.CycleBridge

variable {n b a m : ℕ} {S : Finset (A n)} {u : A n} {r R ρ : ℝ}

/-- This is the precise probabilistic input needed from lines 112–170.
For each radius comparison used by the existing telescope there must be
a distribution on the two masks for which the two specified image tests
are correct with probability ≥ 19/20 at every eligible letter. -/
def ReadingEstimate (S : Finset (A n)) (u : A n) (r ρ : ℝ) : Prop :=
  ∀ a b m, Prepared S u r ρ a b m → Tests S u r a b m

/-- From the filtered power and the two estimates to the existing forecast
interface, with no lcm bound on any pair of periods. -/
theorem forecast_of_tests (hn : Room n) (large : (2:ℝ)^30000 ≤ log (n:ℝ))
    (hρ : ρ ≤ 808/1000) (pr : Prepared S u r ρ a b m) (tests : Tests S u r a b m)
    (low : (start n:ℝ) ≤ volume S r)
    (sep : TightAt S (14*stage r 219) (cutoff n ρ)) (cost : Calm S r) :
    ∃ d, Peak u d ∧ (n:ℝ)^(499/1000:ℝ) ≤ (colour u d).card ∧
      Nonempty (Forecast13 (ball S r) (colour u d) (exp (4855/10000 * volume S r))
        ((ball S r).card:ℝ) ((n:ℝ)^(26601/1000000:ℝ))) := by
  obtain ⟨d,peak,many⟩ := peak13 hn u
  exact ⟨d,peak,many,CycleForecast.forecast_fine hn pr.setup.rad low
    (stage_record pr.setup.rad cost) peak many pr.setup.power pr.setup.size
    (fun D => CycleLong.long_list hn hρ pr tests low sep cost D peak.pos peak.top)
    (divisor13 large peak.pos peak.top)⟩

theorem forecast_of_order (hn : Room n) (large : (2:ℝ)^30000 ≤ log (n:ℝ))
    (hR : 0 ≤ R) (hr : (n:ℝ) * R ≤ r) (hu : u ∈ ball S R)
    (ho : n ^ 3 < orderOf u)
    (read : ReadingEstimate S u r (804/1000)) (base : Level S r (start n))
    (sep : Tight S (14*stage r 219)) (cost : Calm S r) :
    ∃ d, Peak u d ∧ (n:ℝ)^(499/1000:ℝ) ≤ (colour u d).card ∧
      Nonempty (Forecast13 (ball S r) (colour u d) (exp (4855/10000 * volume S r))
        ((ball S r).card:ℝ) ((n:ℝ)^(26601/1000000:ℝ))) := by
  have r0 := (mul_nonneg (Nat.cast_nonneg n) hR).trans hr
  have le : r ≤ 14*stage r 219 := (by linarith : r ≤ 100*r).trans (stage_local r0)
  have ρ : (804:ℝ)/1000 ≤ 808/1000 := by norm_num
  obtain ⟨a,b,m,pr⟩ := prepare_of_order hn ρ hR hr hu ho (sep.mono le)
  exact forecast_of_tests hn large ρ pr (read a b m pr) base.size (tight_at sep) cost

end Six.CycleBridge
end
