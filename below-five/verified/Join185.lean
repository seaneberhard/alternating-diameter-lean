import Ten.LiftInterface
import Endpoint.WordBound

/-!
# From the displacement target to the exponent 4.582

The conclusion below has three hypotheses. The first is the statement
for word balls certified independently in the growth project. The other
two cover the lift and the steps still needed after the opening.
-/
open Filter Real
open scoped Classical
noncomputable section
namespace Ten.Terminal
open Ten.Interval Ten.Passage.Chain
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : Acting (A n) E} {ξ : E}

theorem readEnd (hn : 0 < n) (goal : Goal ρ ξ 4.0819) :
    InputAt ρ ξ 0.024 8.1638 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases goal with cycles|⟨y,lo,hi,tr⟩
  · left
    intro g h
    have c := cycles g h
    rw [capAdd np,capEq,show (2:ℝ)*(4.0819+ -(1/2))=8.1638-1 by norm_num] at c
    exact c
  right
  left
  refine ⟨y,lo,by linarith,?_⟩
  have upper : 1/2 ≤ -log y := Ten.Passage.Chain.half (by linarith) hi
  rw [one_div,log_inv,max_eq_right (by linarith : 1 ≤ 2*(-log y))]
  rw [capAdd np,capEq,show (2:ℝ)*(4.0819+log y)=8.1638-2*(-log y) by ring] at tr
  exact tr

theorem genOfUnit {S : Set (A n)} (gen : Subgroup.closure S = ⊤)
    (small : ∀ g ∈ S, (ρ.gauge ξ).dist g ≤ 1) : Generated (ρ.gauge ξ) := by
  apply top_unique
  rw [← gen]
  exact Subgroup.closure_mono fun g a => small g a

theorem conditional4582 (growth : WordGrowth) (lift : LiftOnHard.{0})
    (finish : AfterOpening.{0}) : ProvedFor 4.582 := by
  rw [show (4.582:ℝ)=(8.1638+1)/2+0.0001 by norm_num]
  apply toDiameter (c:=0.024) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop 0,conditionalTest growth lift finish] with n hn run
  intro S gen k ξ small
  exact readEnd hn (run (genOfUnit gen small))

end Ten.Terminal
end
#print axioms Ten.Terminal.readEnd
#print axioms Ten.Terminal.genOfUnit
#print axioms Ten.Terminal.conditional4582

