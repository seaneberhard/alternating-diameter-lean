import Reduction.AgreeBase

/-! An upper bound on a pairwise agreeing subfamily is enough.
In particular an average bound for two random ball elements suffices. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails Rates
variable {n m d h : ℕ} {S J B : Finset (A n)} {μ : Law B}
    {D : Fin n → Finset (Fin n)} {s w H a r ρ ξ θ G L : ℝ}

/-- Largest subfamily in which every two words agree on at least L letters. -/
def ClusterBound (B : Finset (A n)) (L G : ℝ) : Prop :=
  ∀ T ⊆ B, (∀ Y ∈ T, ∀ Z ∈ T, close L Y Z) → (T.card:ℝ) ≤ G

def pairCount (B : Finset (A n)) (L : ℝ) : ℝ :=
  ((B ×ˢ B).filter (fun p => close L p.1 p.2)).card

theorem ClusterBound.mono {C : Finset (A n)} (cb : ClusterBound B L G) (sub : C ⊆ B) :
    ClusterBound C L G :=
  fun T ht => cb T (ht.trans sub)

theorem Cap.cluster (cap : Cap B L G) (hg : 0 ≤ G) : ClusterBound B L G := by
  intro T ht all
  rcases T.eq_empty_or_nonempty with e | ⟨Z,hz⟩
  · simpa [e] using hg
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (cap Z (ht hz))
  exact fun Y hy => mem_filter.mpr ⟨ht hy,all Y hy Z hz⟩

theorem cluster_of_pairs (hg : 0 ≤ G) (hp : pairCount B L ≤ G^2) : ClusterBound B L G := by
  intro T ht all
  have sub : T ×ˢ T ⊆ (B ×ˢ B).filter (fun p => close L p.1 p.2) := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ht h₁,ht h₂⟩,all _ h₁ _ h₂⟩
  have a : (T.card:ℝ)^2 ≤ pairCount B L := by
    rw [sq,← Nat.cast_mul,← card_product]
    exact Nat.cast_le.mpr (card_le_card sub)
  nlinarith only [a,hp,hg]

end Babai.Alt.Agreement
end
