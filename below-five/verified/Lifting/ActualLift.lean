import Lifting.Blocks
import Lifting.ListLaw
import Join185

/-!
# The pair lift and the remaining hypothesis for exponent 4.582
-/
open Real Equiv Filter Finset Babai.Alt Vtlean.NonVN
open Ten.Passage.Chain
open Diameter250.Faster.Independent
open scoped Classical
noncomputable section
namespace StartLaw

variable {n k t j : ℕ} {R S H δ : ℝ} {D : Ten.Law.Gauge (A n)}
    {p : Ten.Law (A n)} {μ ν : Law (A n)} {Z B : Finset (A n)} {g : A n}

universe v

theorem upgrade : LiftOnHard.{v} :=
  pairReduction volumes transports

theorem opened (growth : WordGrowth) :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Ten.Acting (A n) E} {ξ : E}, Generated (ρ.gauge ξ) → Hard ρ ξ →
      Quarter (ρ.gauge ξ) ∧ Opened ρ ξ :=
  fromQuarter growth upgrade

theorem diameterOfOpening (growth : WordGrowth) (finish : AfterOpening.{0}) :
    Ten.Terminal.ProvedFor 4.582 :=
  Ten.Terminal.conditional4582 growth upgrade finish

end StartLaw
end

#print axioms StartLaw.upgrade
#print axioms StartLaw.opened
#print axioms StartLaw.diameterOfOpening
