import RegularCells.Periods
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The loss of a prime forces many fixed letters in a single cell
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}

local notation "Fix" => Ten.Passage.Reduce.fixed

theorem contains (s : Context J H K) (x : Fin n) :
    cell H K x ⊆ orbit J x := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := (mem_orbit _ _ _).mp (mem_inter.mp hy).1
  exact (mem_orbit _ _ _).mpr ⟨a,s.sub ha,rfl⟩

theorem many_fixed (s : Context J H K) {x : Fin n} (a : keep J (cell H K x))
    (f : a.val.val x = x) (V : Subgroup (Perm (cell H K x)))
    (sub : V ≤ groupAt H K J x) (comm : action J _ a ∈ Subgroup.centralizer (V:Set _)) :
    Nat.card V ≤ (orbit J x ∩ Fix a.val).card := by
  let y := point H K x
  have p : action J _ a y = y := Subtype.ext f
  let valueAt := fun z : V => (z.val y).val
  have inj : Function.Injective valueAt := by
    intro z w h
    exact Subtype.ext (free s.cross J x (sub z.property) (sub w.property) (Subtype.ext h))
  have mem (z : V) : valueAt z ∈ orbit J x ∩ Fix a.val := by
    refine mem_inter.mpr ⟨contains s x (z.val y).property,Ten.Passage.Reduce.memFixed.mpr ?_⟩
    have h : (action J _ a * z.val) y = z.val y := by
      rw [←Subgroup.mem_centralizer_iff.mp comm _ z.property,Perm.mul_apply,p]
    exact congrArg (fun w : cell H K x => w.val) h
  let target := orbit J x ∩ Fix a.val
  let t : V → target := fun z => ⟨valueAt z,mem z⟩
  have up := Nat.card_le_card_of_injective t
    (fun _ _ e => inj (congrArg (fun w : target => w.val) e))
  rwa [Nat.card_eq_fintype_card (α:=↥target), Fintype.card_coe] at up

theorem cell_fixed (s : Context J H K) (hg : g ∈ H) (prime : p.Prime) (hb : b ∈ J)
    (pow : b^p = 1) (fx : b.val x = x)
    (miss : ¬p ∣ (returning K g x).totient) :
    (returning K g x)^2 ≤ (orbit J x ∩ Fix b).card * (cell H K x).card := by
  have m : b.val x ∈ cell H K x := by rw [fx]; exact (partition_cell H K).1 x
  let a : keep J (cell H K x) := ⟨b,keep_cell s.first s.second hb m⟩
  have e : (action J _ a)^p = 1 := by
    rw [←map_pow,show a^p = 1 from Subtype.ext pow,map_one]
  have h : cycle J H K g x ≤ groupAt H K J x := Context.part (Subgroup.zpowers_le.mpr hg)
  have cy := cycle_cyclic J H K g x
  rw [←s.cycle_card hg] at miss ⊢
  obtain ⟨V,sub,comm,big⟩ := PrimeCounts.fixed_part h prime e (normal_action s.first a) miss
  rw [←s.cardinal x]
  exact big.trans (Nat.mul_le_mul_right _ (many_fixed s a fx V (sub.trans h) comm))

#print axioms cell_fixed
end RegularCells
end
