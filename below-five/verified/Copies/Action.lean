import Copies.Select
import InsideGrowth.Force
import Ten.PeriodClasses

/-!
# Restricting the action to the selected copies
-/
open Real Finset Filter Equiv Ten.LocalBreak WeightedTree
open scoped Classical
noncomputable section
namespace Copies
variable {n m k : ℕ} {H K : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)}

open Ten.Passage.Reduce

@[instance_reducible] def Respect.act (s : Respect H X) : MulAction H X where
  smul g x := ⟨g.val.val x.val,s _ g.property _ x.property⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

theorem Respect.fixed_count (s : Respect H X) (g : H) :
    letI := s.act
    (SparseAction.fixed X g).card = (X ∩ fixed g.val).card := by
  let _ := s.act
  let f : X → Fin n := Subtype.val
  have eq : (SparseAction.fixed X g).image f = X ∩ fixed g.val := by
    ext x
    rw [mem_image,mem_inter,memFixed]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,congrArg f (SparseAction.mem_fixed.mp hy)⟩
    rintro ⟨hx,e⟩
    exact ⟨⟨x,hx⟩,SparseAction.mem_fixed.mpr (Subtype.ext e),rfl⟩
  rw [←eq,card_image_of_injective _ (show Function.Injective f from Subtype.val_injective)]

theorem Packed.fixed_count (a : Packed H K m Y X) (h : Across H K) (g : H) :
    letI := a.stable.act
    m * (SparseAction.fixed X g).card ≤ (fixed g.val).card := by
  let _ := a.stable.act
  rw [a.stable.fixed_count]
  exact a.repeat_fixed h g.property

theorem Respect.period_le (s : Respect H X) (g : H) (x : X) :
    letI := s.act
    MulAction.period g x ≤ (orbit H x.val).card := by
  let _ := s.act
  let f : X → X := fun y => g • y
  have lift (i : ℕ) : f^[i] x = g^i • x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,pow_succ',mul_smul]
  have z : (range (MulAction.period g x)).card ≤ (orbit H x.val).card := by
    refine card_le_card_of_injOn (fun i => (f^[i] x).val) ?_ ?_
    · intro i _
      change (f^[i] x).val ∈ orbit H x.val
      rw [lift]
      exact (mem_orbit _ _ _).mpr ⟨(g^i).val,(g^i).property,rfl⟩
    intro i hi j hj e
    have inj := Function.iterate_injOn_Iio_minimalPeriod (f:=f) (x:=x)
    exact inj (mem_range.mp hi) (mem_range.mp hj) (Subtype.ext e)
  rwa [card_range] at z

#print axioms Respect.period_le
#print axioms Packed.fixed_count
end Copies
end
