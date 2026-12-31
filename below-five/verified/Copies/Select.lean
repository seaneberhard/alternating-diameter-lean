import Copies.Block

/-!
# A simultaneous choice on all joint orbits

Every K-invariant test set meets the selected part at most a
1/m fraction as often as it meets the heavy part. This applies
with the same choice to the fixed sets of every member of H.
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}

def heavy (H K : Subgroup (A n)) (m : ℕ) := univ.filter fun x =>
  m*(orbit H x).card ≤ (orbit (H ⊔ K) x).card

theorem heavy_mem : x ∈ heavy H K m ↔ m*(orbit H x).card ≤ (orbit (H ⊔ K) x).card :=
  by simp only [heavy,mem_filter,mem_univ,true_and]

theorem Across.heavy_stable (h : Across H K) (m : ℕ) : Respect (H ⊔ K) (heavy H K m) := by
  intro g hg x hx
  have u : g.val x ∈ orbit (H ⊔ K) x := (mem_orbit _ _ _).mpr ⟨g,hg,rfl⟩
  rw [heavy_mem,h.size u,transport hg]
  exact heavy_mem.mp hx

theorem combine {D U : Fin n → Finset (Fin n)} (sep : (I:Set (Fin n)).PairwiseDisjoint D)
    (a : ∀ i ∈ I, Packed H K m (D i) (U i)) : Packed H K m (I.biUnion D) (I.biUnion U) := by
  have sep' : (I:Set (Fin n)).PairwiseDisjoint U :=
    fun _ hi _ hj ne => Disjoint.mono (a _ hi).sub (a _ hj).sub (sep hi hj ne)
  refine ⟨?_,Respect.many (fun _ h => (a _ h).stable),?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,hi,(a i hi).sub hx⟩
  · rw [card_biUnion sep,card_biUnion sep',mul_sum]
    exact sum_le_sum (fun _ hi => (a _ hi).big)
  intro T s
  rw [slice sep',slice sep,mul_sum]
  exact sum_le_sum (fun _ hi => (a _ hi).test _ s)

theorem Across.select (h : Across H K) (hm : 0 < m) :
    ∃ X, Packed H K m (heavy H K m) X := by
  obtain ⟨I,sub,sep,eq⟩ := split (h.heavy_stable m)
  have a (x : Fin n) : ∃ X, x ∈ I → Packed H K m (orbit (H ⊔ K) x) X := by
    by_cases hx : x ∈ I
    · obtain ⟨X,t⟩ := h.block hm (heavy_mem.mp (sub hx))
      exact ⟨X,fun _ => t⟩
    exact ⟨∅,fun t => False.elim (hx t)⟩
  choose U p using a
  exact ⟨I.biUnion U,eq ▸ combine sep p⟩

theorem Across.fix (h : Across H K) (hg : g ∈ H) :
    Respect K (Ten.Passage.Reduce.fixed g) := by
  intro b hb x hx
  rw [Ten.Passage.Reduce.memFixed] at hx ⊢
  exact (congrArg (fun c : A n => c.val x) (h _ hg _ hb)).trans (congrArg b.val hx)

theorem Packed.repeat_fixed (a : Packed H K m Y X) (h : Across H K) (hg : g ∈ H) :
    m*(X ∩ Ten.Passage.Reduce.fixed g).card ≤ (Ten.Passage.Reduce.fixed g).card :=
  (a.test _ (h.fix hg)).trans (card_le_card inter_subset_right)

#print axioms Across.select
#print axioms Packed.repeat_fixed
end Copies
end
