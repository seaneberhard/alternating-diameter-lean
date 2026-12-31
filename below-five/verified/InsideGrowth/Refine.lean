import InsideGrowth.Join
import Vacancy.Whole

/-!
# Faster refinement10 for applications inside a subgroup
-/
open Finset Equiv Real Filter Ten.Law
open scoped Classical
noncomputable section
namespace Vacancy

universe u v
theorem sparse10 :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} {Ω : Type v} [Group G] [Finite G] [Fintype Ω]
      (f : G →* Perm Ω) (d : Gauge G), Fintype.card Ω ≤ n →
      (∀ x, d.dist x ≤ (n:ℝ)^(0.14:ℝ) → orderOf x ≤ n) →
      ∃ P : Finset Ω, (P.card:ℝ) ≤ 10008*(log (n:ℝ))^2 ∧ Thin f d P n := by
  filter_upwards [JoinScale.obstruction10.{u,v},JoinScale.eventually_far,margins]
    with n obs far safe
  intro G Ω _ _ _ f d deg small
  obtain ⟨P,low,bad⟩ := obs f d deg small
  refine ⟨P,(Nat.cast_le.mpr low.le).trans far.points.2,?_⟩
  intro A sep size
  by_contra! dense
  obtain ⟨Z,sub,eq,full⟩ := at_cost (by unfold radius; positivity) dense (safe _ size)
  exact bad Z (Disjoint.mono_right sub sep) eq full

theorem refinement10 (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} {Ω : Type v} [Group G] [Finite G] [Fintype Ω]
      (f : G →* Perm Ω) (d : Gauge G), Fintype.card Ω ≤ n →
      (∀ x, d.dist x ≤ (n:ℝ)^(0.14:ℝ) → orderOf x ≤ n) →
      ∃ P : Finset Ω, (P.card:ℝ) ≤ 10008*(log (n:ℝ))^2 ∧ Split f d n r P := by
  filter_upwards [sparse10.{u,v},widths r] with n t w
  intro G Ω _ _ _ f d degree low
  obtain ⟨P,c,thin⟩ := t f d degree low
  exact ⟨P,c,thin.refine w.1 w.2⟩

#print axioms sparse10
#print axioms refinement10
end Vacancy
end
