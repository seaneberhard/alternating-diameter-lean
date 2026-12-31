import InsideGrowth.Refine
import Structure.Combined

/-!
# The consequence on all auxiliary actions

A single vector furnished by the diameter obstruction works for all
subgroups and for all their actions on at most n points, including
actions with a kernel and those chosen after previous refinements.
-/
open Real Finset Equiv Filter Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain ShortNormal FromSeed
open scoped Classical
noncomputable section
namespace Vacancy

def limit {G : Type*} [Group G] (d : Gauge G) (K : Subgroup G) : Gauge K where
  dist g := d.dist g.val
  unit := d.unit
  rev x := d.rev x.val
  triangle x y := d.triangle x.val y.val

def Uniform {n : ℕ} (d : Gauge (A n)) (r : ℕ) :=
  ∀ (K : Subgroup (A n)) {Ω : Type} [Fintype Ω] (f : K →* Perm Ω), Fintype.card Ω ≤ n →
    ∃ P : Finset Ω, (P.card:ℝ) ≤ 10008*(log (n:ℝ))^2 ∧ Split f (limit d K) n r P

theorem uniform (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {S : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Counterexample S ξ → Uniform (motion ξ) r := by
  filter_upwards [refinement.{0,0} r,eventually_ge_atTop 1] with n result hn
  intro k S ξ base K Ω _ f degree
  apply result f (limit (motion ξ) K) degree
  intro x h
  have b := (base.periods x.val (h.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn) (by norm_num)))).order
  exact (orderOf_injective K.subtype Subtype.coe_injective x).ge.trans b

theorem situated (growth : WordGrowth) (strong : StrongGrowth) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
    (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley S).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, ShortCycles.Remaining S ξ ∧ Uniform (motion ξ) r := by
  filter_upwards [ShortCycles.remaining growth strong,uniform r] with n existsξ all
  intro S gen big
  obtain ⟨k,ξ,m⟩ := existsξ S gen big
  exact ⟨k,ξ,m,all m.toCounterexample⟩

#print axioms situated
end Vacancy
end
