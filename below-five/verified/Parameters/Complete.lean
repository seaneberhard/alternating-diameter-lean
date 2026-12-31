import Actions.Full
import Parameters.Balance
import Parameters.Radius
import Parameters.Factorial

/-!
# The joining theorem with all constants discharged

The large-degree threshold is uniform in the group, the action and
the gauge. For every small pin set we are allowed to choose the next
block anew.
-/
open Finset Equiv Real Filter JoinActions Ten.Law
open scoped Classical
noncomputable section
namespace JoinScale

theorem parameters {n : ℕ} (s : Far (log (n:ℝ))) (hn : 1 ≤ n) :
    let L := log (n:ℝ)
    Parameters n (k L) (m L) (b L) (r L) (w L) (D L) (t L) (R n) (A L) :=
  ⟨hn,by unfold R; positivity,s.batches,s.block,s.depth,s.space,s.balance⟩

def Offer {G Ω : Type*} [Group G] (f : G →* Perm Ω) (d : Gauge G) (n : ℕ) :=
  let L := log (n:ℝ)
  ∀ P : Finset Ω, P.card < N L → ∃ Z, Disjoint P Z ∧ Z.card=k L ∧ Full f d (R n) P Z

universe u v

theorem assemble :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} {Ω : Type v} [Group G] [Finite G] [Fintype Ω]
      (f : G →* Perm Ω) (d : Gauge G), Fintype.card Ω ≤ n → Offer f d n →
      ∃ x, d.dist x ≤ (n:ℝ)^(0.1:ℝ) ∧ n < orderOf x := by
  filter_upwards [eventually_far,eventually_ge_atTop 1,eventual_price] with n s hn price
  intro G Ω _ _ _ f d degree offer
  obtain ⟨x,c,h⟩ := join_full (f:=f) (d:=d) degree (parameters s hn) rfl s.offer offer
  exact ⟨x,c.trans price,(s.order hn rfl).trans_le h⟩

theorem obstruction :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} {Ω : Type v} [Group G] [Finite G] [Fintype Ω]
      (f : G →* Perm Ω) (d : Gauge G), Fintype.card Ω ≤ n →
      (∀ x, d.dist x ≤ (n:ℝ)^(0.1:ℝ) → orderOf x ≤ n) →
      ∃ P : Finset Ω, P.card < N (log (n:ℝ)) ∧
        ∀ Z, Disjoint P Z → Z.card=k (log (n:ℝ)) → ¬ Full f d (R n) P Z := by
  filter_upwards [assemble.{u,v}] with n yes
  intro G Ω _ _ _ f d degree low
  by_contra! bad
  obtain ⟨x,c,h⟩ := yes f d degree bad
  exact h.not_ge (low _ c)

#print axioms assemble
#print axioms obstruction
end JoinScale
end
