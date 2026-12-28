import Six.NestTour

/-! The two distinguished positions of the signed tour,
paper.tex lines 922–935, 1877–1888. -/
namespace Six.OrbitJumps
open NestTour NestPattern
variable {q : ℕ} [NeZero q]

theorem only (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) (r : Fin q) :
    ¬ (script i c s t u v h hq).unit r → r = 0 ∨ r.val = q/2 := by
  intro bad
  by_cases hr : r.val = 0
  · exact Or.inl (Fin.ext hr)
  · exact Or.inr (Classical.byContradiction fun hh => bad (script_unit i c s t u v h hq r hr hh))

theorem iff_nonunit (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) (r : Fin q) :
    ¬ (script i c s t u v h hq).unit r ↔ r = 0 ∨ r.val = q/2 := by
  refine ⟨only i c s t u v h hq r, ?_⟩
  rintro (rfl | hr)
  · rw [Script.unit, script_first]
    cases s <;> norm_num
  · rw [Script.unit, script_half i c s t u v h hq r hr]
    cases t <;> norm_num

end Six.OrbitJumps
