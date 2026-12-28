import Six.CycleOpposite
import Six.NestUnitSize
import Six.NestFlat

/-!
# Unit jumps at equality in the incidence count

Paper lines 920–935. At equality the components have size at most
three. At degree two one available unit jump suffices. At degree three
the two opposite signed jumps have distinct targets and so exhaust both
other letters of the component.
-/

noncomputable section
namespace Six.NestSaturated
open Classical Finset NestPattern NestBranch NestGraph NestUnitSize

variable {q r : ℕ} [NeZero q] {s : Script q} {P : Pattern r q}
  {x y z : Pos r q} {a b : Bool}

private def dest (y : Pos r q) (a : Bool) := if a then y else prev y


private theorem same_direction (real : Realised s P)
    (hy : y ∈ first s P) (hz : z ∈ first s P)
    (he : (endAt s P y a).1 = (endAt s P z b).1)
    (ht : index P (dest y a) = index P (dest z b)) :
    (endAt s P y a).2 = (endAt s P z b).2 := by
  have hc : colour s y = colour s z := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  have tgt := (eq_label P _ _).mpr ht
  have ju := ((mem_first s P _).mp hy).2.1
  have jv := ((mem_first s P _).mp hz).2.1
  cases a <;> cases b <;>
    simp only [endAt,dest,Bool.false_eq_true,ite_false,ite_true] at hs tgt ⊢
  · exact congrArg Neg.neg (NestUnitLetters.same real ju jv hc tgt hs)
  · exact (NestUnitLetters.opposite real jv ju hc.symm hs.symm tgt.symm).symm
  · exact NestUnitLetters.opposite real ju jv hc hs tgt
  · exact NestUnitLetters.same real ju jv hc hs tgt

private theorem incident (real : Realised s P)
    (he : (endAt s P y a).1 = (colour s x,label P (prev x))) :
    index P (prev x) ≠ index P (dest y a) ∧
      comp s P (colour s x) (index P (prev x)) =
        comp s P (colour s x) (index P (dest y a)) := by
  have hc : colour s y = colour s x := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  rw [← hc]
  cases a
  · have h : index P y = index P (prev x) := (eq_label P _ _).mp hs
    rw [← h]
    exact ⟨(move s P real y).symm,(edge s P y).symm⟩
  · have h : index P (prev y) = index P (prev x) := (eq_label P _ _).mp hs
    rw [← h]
    exact ⟨move s P real y,edge s P y⟩


theorem unit_neighbor (s : Script q) (P : Pattern r q) (real : Realised s P)
    (sat : (first s P).card = E P + 3 * excess s P) (x : Pos r q) :
    ∃ y ∈ first s P, ∃ a, (endAt s P y a).1 = (colour s x,label P (prev x)) ∧
      index P x = index P (dest y a) := by
  obtain ⟨size,h⟩ := saturated s P real sat
  obtain ⟨one,both⟩ := h (colour s x) (prev x)
  by_cases high : (colour s x,label P (prev x)) ∈ H s P
  · obtain ⟨y,hy,a,ea⟩ := both high 1 (Or.inl rfl)
    obtain ⟨z,hz,b,eb⟩ := both high (-1) (Or.inr rfl)
    have ha := congrArg Prod.fst ea
    have hb := congrArg Prod.fst eb
    obtain ⟨iu,hu⟩ := incident (x := x) real ha
    obtain ⟨iv,hv⟩ := incident (x := x) real hb
    have ne : index P (dest y a) ≠ index P (dest z b) := by
      intro e
      have conflict := same_direction real hy hz (ha.trans hb.symm) e
      norm_num [ea,eb] at conflict
    have cap := CycleSaturation.degree s P real size (colour s x) (index P (prev x))
    rcases CycleOpposite.three _ cap (move s P real x) iu iv ne (edge s P x) hu hv with u|v
    · exact ⟨y,hy,a,ha,u⟩
    · exact ⟨z,hz,b,hb,v⟩
  · obtain ⟨y,hy,a,ha⟩ := one
    obtain ⟨iu,hu⟩ := incident (x := x) real ha
    rw [mem_H] at high
    exact ⟨y,hy,a,ha,unique_other _ high (move s P real x) iu (edge s P x) hu⟩

/-- Saturation forces a unit jump between the endpoints of every
double jump, so flattening preserves realizability. -/
theorem flat_real (s : Script q) (P : Pattern r q) (real : Realised s P)
    (sat : (first s P).card = E P + 3 * excess s P) : Realised (NestFlat.flat s) P := by
  apply NestFlat.real real
  intro x _
  obtain ⟨y,hy,a,ha,ht⟩ := unit_neighbor s P real sat x
  have hc : colour s y = colour s x := congrArg Prod.fst ha
  have hs := congrArg Prod.snd ha
  refine ⟨y,((mem_first s P y).mp hy).2.1,hc.symm,?_⟩
  cases a
  · exact Or.inr ⟨((eq_label P y (prev x)).mp hs).symm,ht⟩
  · exact Or.inl ⟨((eq_label P (prev y) (prev x)).mp hs).symm,ht⟩

#print axioms flat_real
end Six.NestSaturated
