import RegularCells.Return

/-!
# Factoring a period on an orbit of a commuting group

Counting copies for the cyclic group gives the number of blocks
traversed by a cycle and the size of its intersection with one block.
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}

open Subgroup
theorem length (g : A n) (x : Fin n) :
    (orbit (zpowers g) x).card = MulAction.period g x := by
  let f := fun z : Fin n => g • z
  have action (i : ℕ) : f^[i] x = g^i • x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,pow_succ',mul_smul]
  have eq : orbit (zpowers g) x = (range (MulAction.period g x)).image (fun i => f^[i] x) := by
    ext z
    rw [mem_image,mem_orbit]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp ha)
      exact ⟨i % MulAction.period g x,mem_range.mpr (Nat.mod_lt _ (Ten.Periods.positive g x)),
        (action _).trans (MulAction.pow_mod_period_smul i)⟩
    rintro ⟨i,_,rfl⟩
    exact ⟨g^i,(zpowers g).pow_mem (mem_zpowers g) i,(action _).symm⟩
  rw [eq,card_image_iff.mpr,card_range]
  exact fun _ hi _ hj e => Function.iterate_injOn_Iio_minimalPeriod (f:=f) (x:=x)
    (mem_range.mp hi) (mem_range.mp hj) e

def returning (K : Subgroup (A n)) (g : A n) (x : Fin n) :=
  (cell (zpowers g) K x).card

def turns (K : Subgroup (A n)) (g : A n) (x : Fin n) :=
  MulAction.period g x / returning K g x

theorem returning_pos (K : Subgroup (A n)) (g : A n) (x : Fin n) : 0 < returning K g x :=
  card_pos.mpr ⟨x,(partition_cell _ _).1 _⟩

theorem factor (h : Across (zpowers g) K) (x : Fin n) :
    MulAction.period g x = turns K g x * returning K g x ∧
    turns K g x * (orbit K x).card ≤ Ten.Periods.count (Fin n) g (MulAction.period g x) := by
  obtain ⟨i,a,b⟩ := h.flip.index x
  rw [length,inter_comm] at b
  change MulAction.period g x = i*returning K g x at b
  have t : turns K g x = i := by rw [turns,b,Nat.mul_div_cancel _ (returning_pos _ _ _)]
  rw [t]
  refine ⟨b,?_⟩
  rw [←a,sup_comm]
  apply card_le_card
  intro y hy
  have k := h.size hy
  rw [length,length] at k
  exact mem_filter.mpr ⟨mem_univ _,k⟩

theorem Context.across (s : Context J H K) (hg : g ∈ H) :
    Across (zpowers g) K := fun a ha => s.cross a (zpowers_le.mpr hg ha)

theorem Context.cycle_card (s : Context J H K) (hg : g ∈ H) (x : Fin n) :
    Nat.card (cycle J H K g x) = returning K g x := s.card_part x (zpowers_le.mpr hg)

#print axioms length
#print axioms factor
#print axioms Context.cycle_card
end RegularCells
end
