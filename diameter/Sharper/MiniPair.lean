import BuildWalk

namespace Diameter250.Faster.Independent.MiniPair

/-- Regard a law on the subtype of a finite set as an ambient law.
All expectations agree after restriction to that set. -/
theorem push {G : Type} (B : Finset G) (μ : Law ↥B) :
    ∃ ν : Law G, ν.support ⊆ B ∧ ∀ f : G → ℝ, ν.ex f = μ.ex (fun i => f i.val) := by
  refine ⟨μ.map (fun i => i.val), ?_, fun _ => rfl⟩
  intro g hg
  obtain ⟨i, _, rfl⟩ := Law.mem_support_map.mp hg
  exact i.property


end Diameter250.Faster.Independent.MiniPair
