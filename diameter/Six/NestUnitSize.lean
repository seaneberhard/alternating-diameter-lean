import Six.NestUnitLetters

/-! Signed unit-incidence count (paper.tex lines 920–931). Each first
jump occupies two distinct signed incidences. At every low incidence the
sign is forced. Only the high incidences can require an extra sign bit. -/

noncomputable section
open Classical Finset
namespace Six.NestUnitSize
open NestPattern NestBranch NestGraph

variable {q r : ℕ} [NeZero q] (s : Script q) (P : Pattern r q)
    {x y : Pos r q} {a b : Bool}

private lemma earlier (real : Realised s P) (hx : x ∈ first s P) (hy : y ∈ first s P)
    (he : endAt s P x a = endAt s P y b) : tick x ≤ tick y := by
  by_contra! ht
  have hc : colour s x = colour s y := congrArg (fun z => z.1.1) he
  have hl := congrArg (fun z => z.1.2) he
  have hj := congrArg Prod.snd he
  apply ((mem_first s P x).mp hx).2.2
  refine ⟨y, ((mem_first s P y).mp hy).1, ht, hc, ?_⟩
  cases a <;> cases b <;>
    simp only [endAt, Bool.false_eq_true, ite_false, ite_true] at hl hj
  · have j : jump s x = jump s y := neg_inj.mp hj
    exact Or.inl ⟨j, NestUnitLetters.rev real hc j hl⟩
  · have j : jump s x = -jump s y := by omega
    exact Or.inr ⟨j, (NestUnitLetters.forced real hc.symm hj.symm hl.symm).symm⟩
  · exact Or.inr ⟨hj,hl⟩
  · exact Or.inl ⟨hj,hl⟩

private lemma distinct (real : Realised s P) (hx : x ∈ first s P) (hy : y ∈ first s P)
    (he : endAt s P x a = endAt s P y b) : (x,a) = (y,b) := by
  have eq : x = y := tick_injective (le_antisymm
    (earlier s P real hx hy he) (earlier s P real hy hx he.symm))
  subst y
  have hl := congrArg (fun z => z.1.2) he
  have hd := (valid s P real).distinct x
  cases a <;> cases b
  · rfl
  · exact False.elim (hd hl.symm)
  · exact False.elim (hd hl)
  · rfl

private def marked (p : Pos r q × Bool) : (Bool × Pos r q) × Bool :=
  let z := endAt s P p.1 p.2
  (z.1, decide (z.1 ∈ H s P ∧ z.2 = -1))

private lemma sign_values (hx : x ∈ first s P) (a : Bool) :
    (endAt s P x a).2 = 1 ∨ (endAt s P x a).2 = -1 := by
  have hj := ((mem_first s P x).mp hx).2.1
  cases a <;> simp only [endAt, Bool.false_eq_true, ite_false, ite_true] <;> omega

private lemma marks_injective (real : Realised s P) :
    ((first s P ×ˢ (univ : Finset Bool) : Finset _) : Set (Pos r q × Bool)).InjOn (marked s P) := by
  rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
  have hx' : x ∈ first s P := (mem_product.mp hx).1
  have hy' : y ∈ first s P := (mem_product.mp hy).1
  have ha : (endAt s P x a).1 = (endAt s P y b).1 := by exact (congrArg Prod.fst he : (marked s P _).1 = _)
  apply distinct s P real hx' hy'
  apply Prod.ext ha
  by_cases high : (endAt s P x a).1 ∈ H s P
  · have hb := congrArg Prod.snd he
    simp only [marked, ← ha, high, true_and, decide_eq_decide] at hb
    have h₁ := sign_values s P hx' a
    have h₂ := sign_values s P hy' b
    omega
  · exact NestUnitLetters.unique s P real x y a b ((mem_first s P x).mp hx').2.1
      ((mem_first s P y).mp hy').2.1 ha high

private def domain :=
  ((univ : Finset Bool) ×ˢ (univ.filter fun x => label P x = x)) ×ˢ {false} ∪
  (H s P ×ˢ {true})

private def used := (first s P ×ˢ univ).image (marked s P)

private lemma used_card (real : Realised s P) :
    (used s P).card = (first s P).card * 2 := by
  rw [used, card_image_of_injOn (marks_injective s P real), card_product, card_univ,
    Fintype.card_bool]

private lemma domain_le : (domain s P).card ≤ 2 * E P + (H s P).card := by
  apply (card_union_le _ _).trans
  simp [card_product, NestUnitLetters.letters_card]

private lemma sub : used s P ⊆ domain s P := by
  intro p hp
  obtain ⟨⟨x,a⟩, _, rfl⟩ := mem_image.mp hp
  unfold marked
  dsimp only
  by_cases h : (endAt s P x a).1 ∈ H s P ∧ (endAt s P x a).2 = -1
  · rw [decide_eq_true h]
    exact mem_union_right _ (mem_product.mpr ⟨h.1, mem_singleton_self _⟩)
  · rw [decide_eq_false h]
    refine mem_union_left _ (mem_product.mpr ⟨mem_product.mpr
      ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, mem_singleton_self _⟩)
    cases a <;> simp [endAt]


theorem first_size (real : Realised s P) :
    (first s P).card ≤ E P + 3 * excess s P := by
  have he := (card_le_card (sub s P)).trans (domain_le s P)
  rw [used_card s P real] at he
  have sz := size s P real
  omega

theorem saturated (real : Realised s P) (sat : (first s P).card = E P + 3 * excess s P) :
    (H s P).card = 6 * excess s P ∧ ∀ c x,
      (∃ y ∈ first s P, ∃ a, (endAt s P y a).1 = (c,label P x)) ∧
      ((c,label P x) ∈ H s P → ∀ d : ℤ, d = 1 ∨ d = -1 →
        ∃ y ∈ first s P, ∃ a, endAt s P y a = ((c,label P x),d)) := by
  have le := card_le_card (sub s P)
  have hc := used_card s P real
  have sz := size s P real
  have hd := domain_le s P
  have eq := eq_of_subset_of_card_le (sub s P) (by omega)
  refine ⟨by omega, ?_⟩
  intro c x
  have base : ((c,label P x),false) ∈ domain s P :=
    mem_union_left _ (mem_product.mpr ⟨mem_product.mpr
      ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, label_label P x⟩⟩, mem_singleton_self _⟩)
  constructor
  · rw [← eq] at base
    obtain ⟨⟨y,a⟩,hm,he⟩ := mem_image.mp base
    exact ⟨y,(mem_product.mp hm).1,a,congrArg Prod.fst he⟩
  · intro large d hu
    have target : ((c,label P x),decide (d = -1)) ∈ domain s P := by
      by_cases h : d = -1
      · rw [decide_eq_true h]
        exact mem_union_right _ (mem_product.mpr ⟨large, mem_singleton_self _⟩)
      · rw [decide_eq_false h]
        exact base
    rw [← eq] at target
    obtain ⟨⟨y,a⟩,hm,he⟩ := mem_image.mp target
    have hy : y ∈ first s P := (mem_product.mp hm).1
    have first_eq : (endAt s P y a).1 = (c,label P x) := by exact (congrArg Prod.fst he : (marked s P _).1 = _)
    refine ⟨y, hy, a, Prod.ext first_eq ?_⟩
    have hsign := congrArg Prod.snd he
    simp only [marked, first_eq, large, true_and, decide_eq_decide] at hsign
    have sign := sign_values s P hy a
    change (endAt s P y a).2 = d
    omega

end Six.NestUnitSize
