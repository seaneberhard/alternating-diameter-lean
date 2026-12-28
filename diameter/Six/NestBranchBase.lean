import Six.NestPattern

/-! First visits and the local transition assumptions on a coincidence
diagram (paper.tex lines 922–931). The target position indexes each jump.
The first position of a tour is treated separately during recovery. -/

noncomputable section
open Classical Finset Six.NestPattern
namespace Six.NestBranch

variable {q r b : ℕ}

def tick (x : Pos r q) : ℕ := x.1.val * q + x.2.val

lemma tick_injective : Function.Injective (tick (r := r) (q := q)) := by
  have strict (x y : Pos r q) (h : x.1.val < y.1.val) : tick x < tick y := by
    have e := Nat.mul_le_mul_right q (show x.1.val + 1 ≤ y.1.val from h)
    rw [Nat.add_mul, one_mul] at e
    unfold tick
    omega
  intro x y h
  have h1 : x.1 = y.1 := by
    apply Fin.ext
    exact le_antisymm (le_of_not_gt (fun e => (strict y x e).ne h.symm))
      (le_of_not_gt (fun e => (strict x y e).ne h))
  unfold tick at h
  rw [h1] at h
  exact Prod.ext h1 (Fin.ext (Nat.add_left_cancel h))

private lemma first (D : Pattern r q) (x : Pos r q) :
    ∃ p, D.r p x ∧ ∀ y, D.r y x → tick p ≤ tick y := by
  let U := univ.filter fun y => D.r y x
  have hx : x ∈ U := mem_filter.mpr ⟨mem_univ _, D.refl x⟩
  obtain ⟨p, hp, h⟩ := exists_min_image U tick ⟨x,hx⟩
  exact ⟨p, (mem_filter.mp hp).2, fun y hy => h y (mem_filter.mpr ⟨mem_univ _,hy⟩)⟩

def label (D : Pattern r q) (x : Pos r q) := (first D x).choose

lemma label_rel (D : Pattern r q) (x : Pos r q) : D.r (label D x) x :=
  (first D x).choose_spec.1

lemma label_le (D : Pattern r q) (x : Pos r q) : tick (label D x) ≤ tick x :=
  (first D x).choose_spec.2 x (D.refl x)

lemma label_eq (D : Pattern r q) (x y : Pos r q) :
    label D x = label D y ↔ D.r x y := by
  constructor
  · intro h
    have e := label_rel D x
    rw [h] at e
    exact D.trans (D.symm e) (label_rel D y)
  · intro h
    exact tick_injective (le_antisymm
      ((first D x).choose_spec.2 _ (D.trans (label_rel D y) (D.symm h)))
      ((first D y).choose_spec.2 _ (D.trans (label_rel D x) h)))

@[simp] lemma label_label (D : Pattern r q) (x : Pos r q) :
    label D (label D x) = label D x :=
  (label_eq D _ _).mpr (label_rel D x)

variable [NeZero q]

def prev (x : Pos r q) : Pos r q := (x.1, x.2 - 1)
def colour (S : Script q) (x : Pos r q) : Bool := S.colour (prev x).2
def jump (S : Script q) (x : Pos r q) : ℤ := S.jump (prev x).2

/-- H consists of the colour/letter incidences in components of size at
least three. The remaining components give forced transitions in either
direction. A signed jump is deterministic even at an incidence in H. -/
structure Valid (S : Script q) (b : ℕ) (D : Pattern r q) (H : Finset (Bool × Pos r q)) : Prop where
  size : H.card ≤ 6*b
  labels : ∀ a ∈ H, label D a.2 = a.2
  distinct : ∀ x, label D (prev x) ≠ label D x
  symmetric : ∀ x, (colour S x, label D (prev x)) ∈ H ↔ (colour S x, label D x) ∈ H
  forced : ∀ x y, colour S x = colour S y → (colour S x, label D (prev x)) ∉ H →
    (label D (prev x) = label D (prev y) → label D x = label D y) ∧
    (label D (prev x) = label D y → label D x = label D (prev y))
  signed : ∀ x y, colour S x = colour S y → jump S x = jump S y →
    label D (prev x) = label D (prev y) → label D x = label D y

  reverse : ∀ x y, colour S x = colour S y → (colour S x, label D (prev x)) ∉ H →
    label D x = label D y → label D (prev x) = label D (prev y)

end Six.NestBranch
