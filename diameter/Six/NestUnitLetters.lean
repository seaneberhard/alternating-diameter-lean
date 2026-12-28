import Six.NestUnitBase

/-!
# Recovering signed unit incidences

Paper lines 922–935. At a component of degree two the other end is
determined. A retained unit jump distinguishes the two directions.
-/

noncomputable section
open Classical Equiv Finset
namespace Six.NestUnitLetters
open NestPattern NestBranch NestGraph

variable {r q : ℕ} [NeZero q] {s : Script q} {P : Pattern r q} {x y : Pos r q}

omit [NeZero q] in
/-- Exactly one first position for each letter of the pattern. -/
theorem letters_card (P : Pattern r q) :
    (univ.filter (fun x : Pos r q => label P x = x)).card = E P := by
  let U := univ.filter (fun x : Pos r q => label P x = x)
  have e : U.image (index P) = univ := by
    ext i
    obtain ⟨z,rfl⟩ := onto P i
    exact iff_of_true (mem_image.mpr
      ⟨label P z, mem_filter.mpr ⟨mem_univ _,label_label P z⟩,
        (index_eq P _ _).mpr (label_rel P z)⟩) (mem_univ _)
  have inj : Set.InjOn (index P) ↑U := by
    intro a ha b hb he
    exact (mem_filter.mp ha).2.symm.trans (((eq_label P a b).mpr he).trans (mem_filter.mp hb).2)
  change U.card = _
  rw [← card_image_of_injOn inj,e,card_univ,Fintype.card_fin]

theorem forced {s : Script q} {P : Pattern r q} (real : Realised s P)
    {x y : Pos r q} (hc : colour s x = colour s y) (ha : jump s x = -jump s y)
    (he : label P (prev x) = label P y) : label P x = label P (prev y) := by
  obtain ⟨_,A,B,w,hw,_,walk⟩ := real
  simp only [label_eq,hw] at he ⊢
  rw [← step s walk x,hc,ha,he,zpow_neg,← step s walk y]
  exact ((if colour s y then B else A)^jump s y).symm_apply_apply _

theorem rev {s : Script q} {P : Pattern r q} (real : Realised s P)
    {x y : Pos r q} (hc : colour s x = colour s y) (ha : jump s x = jump s y)
    (he : label P x = label P y) : label P (prev x) = label P (prev y) := by
  obtain ⟨_,A,B,w,hw,_,walk⟩ := real
  simp only [label_eq,hw] at he ⊢
  rw [← step s walk x,← step s walk y,hc,ha] at he
  exact ((if colour s y then B else A)^jump s y).injective he


theorem directions {X : Type*} (g : Perm X) (v : X) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (keep : g (g v) ≠ v) (he : (g ^ a) v = (g ^ b) v) : a = b := by
  have ne : g v ≠ g⁻¹ v := by
    intro eq
    apply keep
    rw [eq]
    exact g.apply_symm_apply _
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all

theorem same (real : Realised s P)
    (hx : jump s x = 1 ∨ jump s x = -1) (hy : jump s y = 1 ∨ jump s y = -1)
    (hc : colour s x = colour s y)
    (hs : label P (prev x) = label P (prev y)) (ht : label P x = label P y) :
    jump s x = jump s y := by
  obtain ⟨_,A,B,w,hw,_,walk⟩ := real
  simp only [label_eq,hw] at hs ht
  apply directions (if colour s x then B else A) (w (prev x)) hx hy
    ((walk x.1 (prev x).2).2.2 hx)
  rw [step s walk x,ht,hs,hc,step s walk y]

theorem opposite (real : Realised s P)
    (hx : jump s x = 1 ∨ jump s x = -1) (hy : jump s y = 1 ∨ jump s y = -1)
    (hc : colour s x = colour s y)
    (hs : label P (prev x) = label P y) (ht : label P x = label P (prev y)) :
    jump s x = -jump s y := by
  obtain ⟨_,A,B,w,hw,_,walk⟩ := real
  simp only [label_eq,hw] at hs ht
  have neg : -jump s y = 1 ∨ -jump s y = -1 := by omega
  apply directions (if colour s x then B else A) (w (prev x)) hx neg
    ((walk x.1 (prev x).2).2.2 hx)
  rw [step s walk x,ht,hs,hc,zpow_neg,← step s walk y]
  exact (((if colour s y then B else A)^jump s y).symm_apply_apply _).symm


open NestUnitSize

/-- On a low-degree incidence the outward unit jump is unique,
regardless of the directions in which the two tours approach it. -/
theorem unique (s : Script q) (P : Pattern r q) (real : Realised s P)
    (x y : Pos r q) (a b : Bool)
    (hx : jump s x = 1 ∨ jump s x = -1) (hy : jump s y = 1 ∨ jump s y = -1)
    (he : (endAt s P x a).1 = (endAt s P y b).1) (hl : (endAt s P x a).1 ∉ H s P) :
    (endAt s P x a).2 = (endAt s P y b).2 := by
  have hc : colour s x = colour s y := congrArg Prod.fst he
  have he' := congrArg Prod.snd he
  have hl' := he ▸ hl
  cases a <;> cases b <;>
    simp only [endAt,Bool.false_eq_true,ite_false,ite_true] at he' hl hl' ⊢
  · have hs := (valid s P real).reverse x y hc (fun h => hl ((symmetric s P x).mp h)) he'
    exact congrArg Neg.neg (same real hx hy hc hs he')
  · exact (opposite real hy hx hc.symm he'.symm
      (((valid s P real).forced y x hc.symm hl').2 he'.symm)).symm
  · exact opposite real hx hy hc he' (((valid s P real).forced x y hc hl).2 he')
  · exact same real hx hy hc he' (((valid s P real).forced x y hc hl).1 he')

#print axioms letters_card
#print axioms forced
#print axioms rev
#print axioms unique

end Six.NestUnitLetters
