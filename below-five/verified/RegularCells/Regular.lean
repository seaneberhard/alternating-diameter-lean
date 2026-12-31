import RegularCells.Restrict

/-!
# Transitivity and freeness of the local group on an intersection
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies Intersections
open scoped Classical
noncomputable section
namespace RegularCells
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}

def point (H K : Subgroup (A n)) (x : Fin n) : cell H K x :=
  ⟨x,(partition_cell H K).1 _⟩

abbrev groupAt (H K J : Subgroup (A n)) (x : Fin n) :=
  translations H J (cell H K x)

theorem free (c : Across H K) (J : Subgroup (A n)) (x : Fin n)
    {s t : Perm (cell H K x)} (hs : s ∈ groupAt H K J x) (ht : t ∈ groupAt H K J x)
    (e : s (point H K x) = t (point H K x)) : s=t := by
  obtain ⟨u,hu,rfl⟩ := member.mp hs
  obtain ⟨v,hv,rfl⟩ := member.mp ht
  have z : u.val.val x = v.val.val x := congrArg Subtype.val e
  apply Equiv.ext
  intro y
  apply Subtype.ext
  obtain ⟨b,hb,eq⟩ := (mem_orbit _ _ _).mp (mem_inter.mp y.property).2
  change u.val.val y.val = v.val.val y.val
  rw [←eq]
  change (u.val*b).val x = (v.val*b).val x
  rw [c _ hu _ hb,c _ hv _ hb]
  exact congrArg b.val z

theorem transitive (u : Normal J H) (v : Normal J K) (sub : H ≤ J)
    (x : Fin n) (y : cell H K x) :
    ∃ s ∈ groupAt H K J x, s (point H K x) = y := by
  obtain ⟨g,hg,eq⟩ := (mem_orbit _ _ _).mp (mem_inter.mp y.property).1
  have h := keep_cell u v (sub hg) (show g.val x ∈ cell H K x from eq ▸ y.property)
  let t : keep J (cell H K x) := ⟨g,h⟩
  exact ⟨_,member.mpr ⟨t,hg,rfl⟩,Subtype.ext eq⟩

theorem size (c : Across H K) (u : Normal J H) (v : Normal J K)
    (sub : H ≤ J) (x : Fin n) : Nat.card (groupAt H K J x) = (cell H K x).card := by
  let f := fun s : groupAt H K J x => s.val (point H K x)
  have bij : Function.Bijective f := by
    refine ⟨fun s t h => Subtype.ext (free c J x s.property t.property h),?_⟩
    intro y
    obtain ⟨s,hs,e⟩ := transitive u v sub x y
    exact ⟨⟨s,hs⟩,e⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem local_order (c : Across H K) (hg : g ∈ H) (s : keep J (cell H K x)) (e : s.val = g)
    (i : ℕ) :
    (action J _ s)^i = 1 ↔ (g^i).val x = x := by
  subst g
  rw [←map_pow]
  refine ⟨fun eq => ?_,fun eq => ?_⟩
  · exact congrArg (fun w : Perm (cell H K x) => (w (point H K x)).val) eq
  exact free c J x (member.mpr ⟨s^i,H.pow_mem hg i,rfl⟩) (Subgroup.one_mem _) (Subtype.ext eq)

#print axioms size
#print axioms local_order
end RegularCells
end
