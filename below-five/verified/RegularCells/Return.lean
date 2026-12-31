import RegularCells.Regular

/-!
# Measuring the return to the other orbit

The cyclic group induced by all powers returning to the cell has order
the size of the intersection of the cycle with the other orbit.
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}

structure Context (J H K : Subgroup (A n)) : Prop where
  cross : Across H K
  first : Normal J H
  second : Normal J K
  sub : H ≤ J

namespace Context
variable (s : Context J H K)
variable {L : Subgroup (A n)}

theorem part (h : L ≤ H) :
    translations L J I ≤ translations H J I := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := member.mp hw
  exact member.mpr ⟨u,h hu,rfl⟩

include s

theorem card_part (x : Fin n) (h : L ≤ H) :
    Nat.card (translations L J (cell H K x)) = (cell L K x).card := by
  let D := translations L J (cell H K x)
  have inside (t : D) : (t.val (point H K x)).val ∈ cell L K x := by
    refine mem_inter.mpr ⟨?_,(mem_inter.mp (t.val (point H K x)).property).2⟩
    obtain ⟨w,hw,e⟩ := member.mp t.property
    rw [←e]
    exact (mem_orbit _ _ _).mpr ⟨w.val,hw,rfl⟩
  let f := fun t : D => (⟨_,inside t⟩ : cell L K x)
  have bij : Function.Bijective f := by
    constructor
    · intro p q eq
      exact Subtype.ext (free s.cross J x (part h p.property) (part h q.property)
        (Subtype.ext (congrArg (fun z : cell L K x => z.val) eq)))
    intro y
    obtain ⟨g,hg,e⟩ := (mem_orbit _ _ _).mp (mem_inter.mp y.property).1
    have mem : g.val x ∈ cell H K x := mem_inter.mpr
      ⟨(mem_orbit _ _ _).mpr ⟨g,h hg,rfl⟩,e ▸ (mem_inter.mp y.property).2⟩
    let w : keep J (cell H K x) := ⟨g,keep_cell s.first s.second (s.sub (h hg)) mem⟩
    exact ⟨⟨_,member.mpr ⟨w,hg,rfl⟩⟩,Subtype.ext e⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem cardinal (x : Fin n) : Nat.card (groupAt H K J x) = (cell H K x).card :=
  size s.cross s.first s.second s.sub x

theorem divides (x : Fin n) (h : L ≤ H) : (cell L K x).card ∣ (cell H K x).card := by
  rw [←s.cardinal x,←s.card_part x h]
  exact Subgroup.card_dvd_of_le (part h)

end Context

def cycle (J H K : Subgroup (A n)) (g : A n) (x : Fin n) :=
  translations (Subgroup.zpowers g) J (cell H K x)

theorem cyclic_image (L J : Subgroup (A n)) [IsCyclic L] (I : Finset (Fin n)) :
    IsCyclic (translations L J I) := by
  have c : IsCyclic (L.subgroupOf (keep J I)) := by
    let f : L.subgroupOf (keep J I) →* L :=
      { toFun := fun z => ⟨z.val.val,z.property⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    exact isCyclic_of_injective f (fun _ _ e => Subtype.ext (Subtype.ext
      (congrArg (fun z : L => z.val) e)))
  let M := L.subgroupOf (keep J I)
  let f : M →* translations L J I :=
    { toFun := fun z => ⟨action J I z.val,member.mpr ⟨z.val,z.property,rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  apply isCyclic_of_surjective f
  intro y
  obtain ⟨w,hw,e⟩ := member.mp y.property
  exact ⟨⟨w,hw⟩,Subtype.ext e⟩

theorem cycle_cyclic (J H K : Subgroup (A n)) (g : A n) (x : Fin n) :
    IsCyclic (cycle J H K g x) :=
  cyclic_image _ _ _

#print axioms Context.card_part
#print axioms cycle_cyclic
end RegularCells
end
