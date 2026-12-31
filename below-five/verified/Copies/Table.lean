import Copies.Orbits

/-!
# Counting on each joint orbit

The set of K-invariant letters may in particular be a K-orbit
or the fixed set of an element centralizing K.
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}

theorem Respect.whole (H : Subgroup (A n)) (x : Fin n) : Respect H (orbit H x) := by
  intro g hg y hy
  obtain ⟨a,ha,rfl⟩ := (mem_orbit _ _ _).mp hy
  exact (mem_orbit _ _ _).mpr ⟨g*a,H.mul_mem hg ha,rfl⟩

theorem Respect.sub (a : Respect K X) (h : H ≤ K) : Respect H X :=
  fun _ hg => a _ (h hg)

theorem Respect.inside (a : Respect H X) (hx : x ∈ X) : orbit H x ⊆ X := by
  intro y hy
  obtain ⟨g,hg,rfl⟩ := (mem_orbit _ _ _).mp hy
  exact a _ hg _ hx

theorem Respect.many {D : Fin n → Finset (Fin n)} (a : ∀ i ∈ I, Respect H (D i)) :
    Respect H (I.biUnion D) := by
  intro g hg y hy
  obtain ⟨i,hi,u⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨i,hi,a i hi _ hg _ u⟩

theorem split (p : Respect H Y) : ∃ I ⊆ Y, (I:Set (Fin n)).PairwiseDisjoint (orbit H) ∧
    I.biUnion (orbit H) = Y := by
  obtain ⟨I,sub,sep,all⟩ := (parts H).split Y
  refine ⟨I,sub,sep,Subset.antisymm (biUnion_subset.mpr (fun _ h => p.inside (sub h))) ?_⟩
  simpa only [Finset.subset_iff,mem_biUnion] using all

theorem slice {D : Fin n → Finset (Fin n)} (sep : (I:Set (Fin n)).PairwiseDisjoint D)
    (T : Finset (Fin n)) :
    (I.biUnion D ∩ T).card = ∑ i ∈ I, (D i ∩ T).card := by
  rw [biUnion_inter]
  exact card_biUnion (fun i hi j hj ne => Disjoint.mono inter_subset_left inter_subset_left
    (sep hi hj ne))

theorem Across.table (h : Across H K) (p : I ⊆ orbit (H ⊔ K) x)
    (s : (I:Set (Fin n)).PairwiseDisjoint (orbit H)) (a : Respect K T) :
    (I.biUnion (orbit H) ∩ T).card = I.card*(orbit H x ∩ T).card := by
  rw [slice s,←smul_eq_mul,←sum_const]
  exact sum_congr rfl (fun y hy => h.share (p hy) a)

theorem Across.total (h : Across H K) (p : I ⊆ orbit (H ⊔ K) x)
    (s : (I:Set (Fin n)).PairwiseDisjoint (orbit H)) :
    (I.biUnion (orbit H)).card = I.card*(orbit H x).card := by
  rw [card_biUnion s,←smul_eq_mul,←sum_const]
  exact sum_congr rfl (fun y hy => h.size (p hy))

theorem Across.index (h : Across H K) (x : Fin n) :
    ∃ m : ℕ, (orbit (H ⊔ K) x).card = m*(orbit H x).card ∧
      (orbit K x).card = m*(orbit H x ∩ orbit K x).card := by
  obtain ⟨I,p,s,e⟩ := split ((Respect.whole (H ⊔ K) x).sub le_sup_left)
  have a := h.total p s
  have b := h.table p s (Respect.whole K x)
  rw [e] at a
  rw [e,inter_eq_right.mpr (inc le_sup_right x)] at b
  exact ⟨_,a,b⟩

#print axioms Across.table
#print axioms Across.index
end Copies
end
