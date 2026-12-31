import FromWord.Scaled
import Formation.Step41
import Refine.Retained
import FromWord.Progress

/-!
# The regular test vector with a change of scale and no change of direction
-/
open Real Filter Finset Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain
open scoped Classical
noncomputable section
open Six
namespace FromSeed
variable {β : ℝ} {n k : ℕ} {g : A n} {ξ : SumSpace (A n) k} {μ : Law (A n)}

def tuple (β : ℝ) (ξ : SumSpace (A n) k) : Six.OnAlt.Vector n k := WithLp.ofLp (scaled β ξ)

theorem exactMotion (a : A n) :
    TraceFinal.D (tuple β ξ) a = (motion (scaled β ξ)).dist a := by
  unfold TraceFinal.D tuple
  rfl

theorem energy (hn : Room n)
    (s : μ.support ⊆ lettersAt (motion ξ) ((n:ℝ)^(1.0005+β:ℝ))) :
    OnAlt.Energy (tuple β ξ) μ ≤ 4 := by
  rw [OnAlt.Energy,TraceFinal.energy_eq]
  simp only [exactMotion]
  exact cheapLaw hn s

theorem origin (hn : Room n) (h : Ten.Passage.Chain.Short.AtPrice β (combined (A n) k) ξ g) :
    ∃ V : Law (A n), OnAlt.TrainingSeed univ V g (tuple β ξ) := by
  obtain ⟨V,s,m⟩ := StartLaw.pointwise h.tune
  refine ⟨V,⟨fun a _ => allLetters hn (by norm_num) a,m⟩,allLetters hn (by norm_num) g,
    h.long,energy hn s,?_⟩
  intro j
  rw [exactMotion]
  exact powerCost hn h (by exact_mod_cast OnAlt.cutoff_pos hn)
    (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg n) (0.56:ℝ))) j

theorem readLength {r : ℝ} {a : A n} {o : WalkState.Ordinary (A n)}
    (hg : a ∈ WalkStabiliser.ball (WalkState.metric (tuple β ξ) o) r) :
    (motion (scaled β ξ)).dist a ≤ r := by
  rw [← exactMotion]
  exact WalkMasks.cost ((WalkStabiliser.mem_ball (WalkState.metric (tuple β ξ) o)).mp hg)

open CostSaving Training Ten.Interval

/-- The early price suffices or we have already paid for a tuple trace. -/
theorem paidTrace (hn : Room n) {o : WalkState.Ordinary (A n)} {q : State}
    (good : Good (tuple β ξ) o q) (paid : WordProgress.Paid β n q) :
    M₀*q.r ≤ (n:ℝ)^(0.4474-β:ℝ) ∨
      Reached (combined (A n) k) ξ 0.022 (cap n 1.4648) := by
  by_cases lowK : q.k ≤ (n:ℝ)^(0.022:ℝ)
  · exact .inl (paid.2 lowK)
  right
  rw [show (1.4648:ℝ) = (0.4643-β) + (1.0005+β) by ring]
  exact Retained.onLevel hn good
    (fun a => (exactMotion (β:=β) a).trans (readMotion (β:=β) ξ a)) paid.1 (le_of_not_ge lowK)

theorem logBound (hn : Room n) (h : Ten.Passage.Chain.Short.AtPrice β (combined (A n) k) ξ g)
    (o : WalkState.Ordinary (A n)) (q : State)
    (good : Good (tuple β ξ) o q) (paid : WordProgress.Paid β n q) :
    q.U < (n:ℝ)^(0.0241:ℝ) := by
  rw [good.vol]
  have le := le_mul_of_one_le_left q.hr.le (by norm_num [M₀] : 1 ≤ M₀)
  rcases paidTrace hn good paid with early|high
  · exact smallLog hn.pos h (WalkStabiliser.ball_one _ q.hr.le)
      (fun _ ha => (readLength ha).trans (le.trans early))
  exact lt_of_le_of_lt (logLarger hn.pos (WalkStabiliser.ball_one _ q.hr.le)
    (fun _ ha => (readLength ha).trans (le.trans paid.1))) (h.volume.2 high)

theorem free (hn : Room n) (h : Ten.Passage.Chain.Short.AtPrice β (combined (A n) k) ξ g)
    (o : WalkState.Ordinary (A n)) (q : State)
    (_good : Good (tuple β ξ) o q) (paid : WordProgress.Paid β n q) :
    ¬Fixed (tuple β ξ) o q.r := by
  rintro ⟨a,ha,ne,big⟩
  exact (noFixed hn.pos h ((readLength ha).trans paid.1) ne).not_ge big

end FromSeed
end

#print axioms FromSeed.exactMotion
#print axioms FromSeed.energy
#print axioms FromSeed.origin
#print axioms FromSeed.readLength
#print axioms FromSeed.paidTrace
#print axioms FromSeed.logBound
#print axioms FromSeed.free
