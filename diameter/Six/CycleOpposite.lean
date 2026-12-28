import Six.CycleSaturation

/-! Identifying a saturated double jump via its two neighbours
on the same colour, paper.tex lines 1879–1884. -/

noncomputable section
open Classical Finset
namespace Six.CycleOpposite
open NestGraph

theorem three {A B : Type*} [Fintype A] (f : A → B) {i j u v : A}
    (cap : (fibre f (f i)).card ≤ 3) (ij : i ≠ j) (iu : i ≠ u) (iv : i ≠ v)
    (uv : u ≠ v) (hj : f i = f j) (hu : f i = f u) (hv : f i = f v) :
    j = u ∨ j = v := by
  by_contra! ne
  have sub : ({i,j,u,v} : Finset A) ⊆ fibre f (f i) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [fibre,← hj,← hu,← hv]
  have e := (card_le_card sub).trans cap
  simp [ij,iu,iv,uv,ne.1,ne.2] at e

end Six.CycleOpposite
end
