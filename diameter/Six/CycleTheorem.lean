import Six.CycleDecay

/-!
# Forecast from powers up to n

Paper.tex, lines 47–215. The peak is read at the usual precision
of FineForecast. The tests come from the two opening masks. No
hypothesis on the distribution of the reading scores remains.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
open Diameter250 Diameter250.Faster
open Six.CycleList Six.CycleSecond
namespace Six.CycleTheorem

variable {n : ℕ} {u : A n} {S : Finset (A n)} {r R : ℝ}

theorem forecast (hn : Room n) (large : (2:ℝ)^30000 ≤ log (n:ℝ))
    (hR : 0 ≤ R) (hr : (n:ℝ) * R ≤ r) (hu : u ∈ ball S R)
    (ho : n ^ 3 < orderOf u) (base : Level S r (start n))
    (sep : Tight S (14*stage r 219)) (cost : Calm S r) :
    ∃ d, Peak u d ∧ (n:ℝ)^(499/1000:ℝ) ≤ (colour u d).card ∧
      Nonempty (Forecast13 (ball S r) (colour u d) (exp (4855/10000 * volume S r))
        ((ball S r).card:ℝ) ((n:ℝ)^(26601/1000000:ℝ))) :=
  CycleProof.forecast hn large hR hr hu ho (CycleDecay.estimates n) base sep cost

end Six.CycleTheorem
end
