import Reduction.OverlapBase

namespace Babai.Alt.Overlap
open Finset

/-- Maximise over all large fibres at each auxiliary choice. The hypothesis
    for arbitrary selections then controls the mean of these maxima. -/
theorem fibre_choice {n : ℕ} {T : Type} {D : Finset T} (ρ : Law D)
    (B : Finset (A n)) {H c : ℝ} (hh : 0 < H) (hb : H ≤ (B.card:ℝ))
    (f : T → (J : Finset (A n)) → J.Nonempty → ℝ)
    (nn : ∀ t J hj, 0 ≤ f t J hj)
    (avg : ∀ (J : T → Finset (A n)) (hj : ∀ t, (J t).Nonempty),
      (∀ t, J t ⊆ B) → (∀ t, H ≤ ((J t).card:ℝ)) →
      ρ.mean (fun t => f t (J t) (hj t)) ≤ c) :
    ∃ r : T → ℝ, (∀ t ∈ D, 0 ≤ r t) ∧ ρ.mean r ≤ c ∧
      ∀ t ∈ D, ∀ J ⊆ B, H ≤ (J.card:ℝ) → ∀ hj : J.Nonempty, f t J hj ≤ r t := by
  classical
  let pool := B.powerset.filter fun J => H ≤ (J.card : ℝ)
  have mem (J : Finset (A n)) : J ∈ pool ↔ J ⊆ B ∧ H ≤ (J.card : ℝ) := by
    simp only [pool, mem_filter, mem_powerset]
  have ready : pool.Nonempty := ⟨B, (mem B).mpr ⟨Subset.rfl, hb⟩⟩
  let g (t : T) (J : Finset (A n)) := if hj : J.Nonempty then f t J hj else 0
  choose J hJ hi using fun t : T => pool.exists_max_image (g t) ready
  have big (t : T) := ((mem _).mp (hJ t)).2
  have hj (t : T) : (J t).Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le (big t)))
  refine ⟨fun t => f t (J t) (hj t), fun t _ => nn t _ _,
    avg J hj (fun t => ((mem _).mp (hJ t)).1) big, ?_⟩
  intro t _ K sub sz hk
  simpa only [g, dite_eq_left hk, dite_eq_left (hj t)] using hi t K ((mem K).mpr ⟨sub, sz⟩)

end Babai.Alt.Overlap
