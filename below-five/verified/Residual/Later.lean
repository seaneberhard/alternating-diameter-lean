import Residual.Tests
import FromWord.Reduction

/-!
# Additional tests at larger displacements
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
namespace Residual
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}


theorem midTest : LateTest.{v} 1.532 0.555 0.445 4.2978 := by
  refine afterFixed (y:=0.1099) (z:=2.2781) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  refine delayed (M:=2.2786) Check.high1099 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num)
  rw [div_self (by norm_num),log_one]
  norm_num

theorem highTest : LateTest.{v} 1.611 0.57 0.43 4.2978 := by
  refine afterFixed (y:=0.1399) (z:=2.4237) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  refine delayed (M:=2.424) Check.high1399 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num)
  rw [div_self (by norm_num),log_one]
  norm_num

theorem noninvTest : LateTest.{v} 1.807 0.555 0 4.2978 := by
  refine afterFixed (y:=0.1099) (z:=2.108) (by norm_num) (by norm_num)
    (by norm_num [Tables.target]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  refine delayed (M:=2.109) Check.high1099 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ (by norm_num)
  rw [div_self (by norm_num),log_one]
  norm_num

/-- Three tests cover the trade-offs between displacement and fixed
points needed in the commutator argument. The period and repeated-power
estimates must hold for this same vector. -/
structure Later (ρ : Acting L E) (ξ : E) : Prop where
  mid : ∀ g : L, (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.532:ℝ) → g ≠ 1 →
    F g < (n:ℝ)^(0.555:ℝ)
  high : ∀ g : L, (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.611:ℝ) → g ≠ 1 →
    F g < (n:ℝ)^(0.57:ℝ)
  noninv : ∀ g : L, (ρ.gauge ξ).dist g ≤ (n:ℝ)^(1.807:ℝ) → g*g ≠ 1 →
    F g < (n:ℝ)^(0.555:ℝ)
  repetition : ∀ g : L, n < orderOf g → (ρ.gauge ξ).dist g ≤ (n:ℝ)^(0.55:ℝ) →
    Sparse g 0.50695 ∧ (∀ h : L, (ρ.gauge ξ).dist h ≤ (n:ℝ)^(1.092:ℝ) →
      h*h ≠ 1 → F h < (n:ℝ)^(0.511:ℝ))

theorem later :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting L E} {ξ : E} {p : Law L},
      L ≤ alternatingGroup (Fin n) → ¬Goal ρ ξ 4.2978 → ¬Goal ρ ξ 4.2979 → Opened ρ ξ →
      (∃ g, Aid ρ ξ p g) → Later ρ ξ := by
  filter_upwards [midTest.{v},highTest.{v},noninvTest.{v},Short.regularize.{v},eventually_ge_atTop 2]
    with n mid high noninv regular h
  intro L E _ _ ρ ξ p even bad failed op aux
  obtain ⟨g,a⟩ := aux
  have npos : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have np := npos.le
  refine ⟨fun g => allFixed ?_,fun g => allFixed ?_,fun g => fewFixed ?_,?_⟩
  · rw [show (1:ℝ)-0.555=0.445 by norm_num]
    exact fun sig => bad (mid a sig)
  · rw [show (1:ℝ)-0.57=0.43 by norm_num]
    exact fun sig => bad (high a sig)
  · exact fun sig => bad (noninv a sig)
  intro g long short
  obtain ⟨thin,stop,base⟩ := op.step g long short
  obtain ⟨p',ready'⟩ := base.ready (s:=1.075) np (by norm_num)
  have refined := regular even failed ready' long short thin.bound
  exact ⟨fun k => (refined.thin k).trans_lt
    (rpow_lt_rpow_of_exponent_lt npos (by norm_num)),stop⟩

end Residual
end Chain
end Ten.Passage
end
#print axioms Ten.Passage.Chain.Residual.later
