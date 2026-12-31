import Lifting.LawCorrespondence
import Subset.Step06

/-!
# List sampling and explicit word lengths for products and reversals
-/
open Real Equiv Filter Finset Babai.Alt Vtlean.NonVN
open Ten.Passage.Chain
open Diameter250.Faster.Independent
open scoped Classical
noncomputable section
namespace StartLaw

variable {n k t j : ℕ} {R S H δ : ℝ} {D : Ten.Law.Gauge (A n)}
    {p : Ten.Law (A n)} {μ ν : Law (A n)} {Z B : Finset (A n)} {g : A n}

open PowerBase
theorem drawList (z : MovingSet D R H Z) :
    ∃ b : Law (A n), b.support ⊆ lettersAt D R ∧ (∀ g, b.mass g ≤ exp (-H)) ∧
      ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h → (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card:ℝ) := by
  refine ⟨unifOn Z z.nonempty,?_,?_,?_⟩
  · rw [support_unifOn]
    exact fun g h => (letterMember _).mpr (z.short g h)
  · intro g
    rw [mass_unifOn]
    split
    · exact z.atom
    exact (exp_pos _).le
  rw [support_unifOn]
  exact z.motion

theorem widenLetters (h : μ.support ⊆ lettersAt D R) (e : R ≤ S) :
    μ.support ⊆ lettersAt D S :=
  fun g u => (letterMember g).mpr (((letterMember _).mp (h u)).trans e)

theorem pureLetters (h : 0 ≤ R) : (Law.pure 1).support ⊆ lettersAt D R := by
  rw [Law.support_pure,singleton_subset_iff,letterMember,D.unit]
  exact h

theorem productLetters (u : μ.support ⊆ lettersAt D R) (v : ν.support ⊆ lettersAt D S) :
    (conv μ ν).support ⊆ lettersAt D (R+S) := by
  intro g hg
  obtain ⟨a,ha,h⟩ := Law.mem_support_bind.mp hg
  obtain ⟨b,hb,rfl⟩ := Law.mem_support_map.mp h
  exact (letterMember _).mpr ((D.triangle _ _).trans (add_le_add
    ((letterMember _).mp (u ha)) ((letterMember _).mp (v hb))))

theorem stepLetters (r : 0 ≤ R) (u : μ.support ⊆ lettersAt D R) :
    (BuildWalk.step μ).support ⊆ lettersAt D R := by
  apply BuildWalk.half_support (pureLetters r)
  apply BuildWalk.half_support u
  intro g h
  obtain ⟨a,ha,rfl⟩ := Law.mem_support_map.mp h
  rw [letterMember,D.rev]
  exact (letterMember _).mp (u ha)

theorem lazyLetters (r : 0 ≤ R) (u : μ.support ⊆ lettersAt D R) :
    (M μ μ).support ⊆ lettersAt D R :=
  BuildWalk.half_support (pureLetters r) (BuildWalk.half_support u u)

theorem walkLetters (u : μ.support ⊆ lettersAt D R) (j : ℕ) :
    (walk μ j).support ⊆ lettersAt D (j*R) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,walk]
    exact pureLetters le_rfl
  | succ j ih =>
    rw [walk,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact productLetters u ih

end StartLaw
end

#print axioms StartLaw.drawList
#print axioms StartLaw.widenLetters
#print axioms StartLaw.productLetters
#print axioms StartLaw.stepLetters
#print axioms StartLaw.lazyLetters
#print axioms StartLaw.walkLetters
