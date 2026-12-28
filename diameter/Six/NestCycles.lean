import Six.NestPattern
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel

/-!
# Cycle diagrams

Paper.tex lines 922–935. When every vertex has degree two, a single
coincidence determines the relative motion of both tours. The two possible
orientations are distinguished by the colour at the coincidence.
-/

noncomputable section
namespace Six.NestCycles

open Six.NestPattern Classical
open scoped Fin.CommRing

variable {q r : ℕ} [NeZero q] {s : Script q} {P : Pattern r q}
variable {a b : Fin r} {i j : Fin q}

private lemma prev_colour (c : s.colour i ≠ s.colour j) :
    s.colour i = s.colour (j-1) := by
  have h : s.colour j = !s.colour (j-1) := by simpa using s.alternates (j-1)
  rw [h] at c
  cases hi : s.colour i <;> cases hj : s.colour (j-1) <;> simp_all

private lemma reverse_step (H : Cycle s P) (e : P.r (a,i) (b,j))
    (c : s.colour i ≠ s.colour j) :
    P.r (a,i+1) (b,j-1) ∧ s.colour (i+1) ≠ s.colour (j-1) ∧
    (s.unit i → s.unit (j-1) → s.jump i = -s.jump (j-1)) := by
  have cc := prev_colour c
  obtain ⟨he, hs⟩ := H.backward a b i (j-1) (by simpa using e) cc
  exact ⟨he, by rw [s.alternates, cc]; simp, hs⟩

private lemma parallel (H : Cycle s P) (e : P.r (a,i) (b,j))
    (c : s.colour i = s.colour j) (t : Fin q) :
    P.r (a,i+t) (b,j+t) ∧ s.colour (i+t) = s.colour (j+t) := by
  have aux (u : ℕ) : P.r (a,i+u) (b,j+u) ∧ s.colour (i+u) = s.colour (j+u) := by
    induction u with
    | zero => simpa using And.intro e c
    | succ u ih =>
      rw [Nat.cast_succ, ← add_assoc, ← add_assoc]
      exact ⟨(H.forward _ _ _ _ ih.1 ih.2).1, by rw [s.alternates, s.alternates, ih.2]⟩
  simpa using aux t.val

private lemma reverse (H : Cycle s P) (e : P.r (a,i) (b,j))
    (c : s.colour i ≠ s.colour j) (t : Fin q) :
    P.r (a,i+t) (b,j-t) ∧ s.colour (i+t) ≠ s.colour (j-t) := by
  have aux (u : ℕ) : P.r (a,i+u) (b,j-u) ∧ s.colour (i+u) ≠ s.colour (j-u) := by
    induction u with
    | zero => simpa using And.intro e c
    | succ u ih =>
      rw [Nat.cast_succ, ← add_assoc, ← sub_sub]
      have h := reverse_step H ih.1 ih.2
      exact ⟨h.1, h.2.1⟩
  simpa using aux t.val

/-- With no rotational or reflection symmetry, a coincidence is only possible
at the same index of the same tour. The comparison only concerns unit jumps. -/
theorem principal (H : Cycle s P) (good : ¬ s.Bad) (x y : Pos r q) :
    P.r x y ↔ x = y := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  refine ⟨fun e => ?_, fun h => h ▸ P.iseqv.refl _⟩
  by_cases c : s.colour i = s.colour j
  · by_cases same : i = j
    · subst j
      have h : P.r (a,0) (b,0) := by simpa using (parallel H e c (-i)).1
      rw [H.start _ _ h]
    apply False.elim
    apply good
    refine Or.inl ⟨j-i, sub_ne_zero.mpr (Ne.symm same), ?_⟩
    intro t
    obtain ⟨p,h⟩ := parallel H e c (t-i)
    rw [show i+(t-i) = t by abel, show j+(t-i) = j-i+t by abel] at p h
    exact (H.forward _ _ _ _ p h).2
  · apply False.elim
    apply good
    refine Or.inr ⟨j+i-1, ?_⟩
    intro t
    obtain ⟨p,h⟩ := reverse H e c (t-i)
    have f := (reverse_step H p h).2.2
    rw [show i+(t-i) = t by abel, show j-(t-i)-1 = j+i-1-t by abel] at f
    exact f


/-- Within one tour the reversed orientation is impossible. Repeatedly
shortening the intervening segment by two steps would produce a loop. -/
private lemma same_colour (H : Cycle s P) (e : P.r (a,i) (a,j)) :
    s.colour i = s.colour j := by
  have aux (k : ℕ) (x : Fin q) (h : P.r (a,x) (a,x+k)) :
      s.colour x = s.colour (x+k) := by
    induction k using Nat.twoStepInduction generalizing x with
    | zero => simp
    | one => exact False.elim (H.moves _ _ (by simpa using h))
    | more k ih _ =>
      by_contra hne
      obtain ⟨he, hc, _⟩ := reverse_step H h hne
      rw [show x + ((k+2:ℕ):Fin q) - 1 = x+1+k by push_cast; ring] at he hc
      exact hc (ih (x+1) he)
  simpa using aux (j-i).val i (by simpa using e)

private lemma translate (H : Cycle s P) (e : P.r (a,i) (a,j)) (t : Fin q) :
    P.r (a,i+t) (a,j+t) :=
  (parallel H e (same_colour H e) t).1

/-- The first return to a starting position determines all coincidences on
that tour. A period of q is allowed, and is stored as q−1. -/
private lemma period (H : Cycle s P) (a : Fin r) :
    ∃ d : Fin q, ∀ x y : Fin q, P.r (a,x) (a,y) ↔ (y-x).val % (d.val+1) = 0 := by
  let A (k : ℕ) := P.r (a,0) (a,(k : Fin q))
  have ex : ∃ k : ℕ, 0 < k ∧ A k :=
    ⟨q, NeZero.pos q, by simp [A]⟩
  let d := Nat.find ex
  have hd : 0 < d ∧ A d := Nat.find_spec ex
  have le : d ≤ q := Nat.find_min' ex ⟨NeZero.pos q, by simp [A]⟩
  have iff_mod (k : ℕ) : A k ↔ k % d = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases lt : k < d
      · rw [Nat.mod_eq_of_lt lt]
        refine ⟨fun e => ?_, fun e => by subst k; simp [A]⟩
        by_contra ne
        exact lt.not_ge (Nat.find_min' ex ⟨Nat.pos_of_ne_zero ne,e⟩)
      have ge := le_of_not_gt lt
      have dp := hd.1
      have move := translate H hd.2 ((k-d : ℕ) : Fin q)
      rw [zero_add, ← Nat.cast_add, Nat.add_sub_of_le ge] at move
      rw [Nat.mod_eq_sub_mod ge, ← ih (k-d) (by omega)]
      exact ⟨fun h => P.iseqv.trans h (P.iseqv.symm move), fun h => P.iseqv.trans h move⟩
  have dp := hd.1
  refine ⟨⟨d-1, by omega⟩, ?_⟩
  intro x y
  change _ ↔ (y-x).val % (d-1+1) = 0
  rw [Nat.sub_add_cancel dp, ← iff_mod]
  simp only [A, Fin.cast_val_eq_self]
  exact ⟨fun h => by simpa [sub_eq_add_neg] using translate H h (-x),
    fun h => by simpa using translate H h x⟩


/-- A connected diagram is encoded by a first period and an offset.
In a disconnected diagram both periods are recorded instead. -/
abbrev Code (q : ℕ) := Bool × Fin q × Fin q

private def align (s : Script q) (a : Fin r) (t : Fin q) (x : Pos r q) : Fin q :=
  if x.1 = a then x.2 else
    if s.colour 0 = s.colour t then t + x.2 else t - x.2

def decode (s : Script q) (a : Fin r) (C : Code q) (x y : Pos r q) : Prop :=
  if C.1 then
    (align s a C.2.2 y - align s a C.2.2 x).val % (C.2.1.val + 1) = 0
  else
    x.1 = y.1 ∧ (y.2-x.2).val % ((if x.1 = a then C.2.1 else C.2.2).val + 1) = 0

private lemma start_meets (H : Cycle s P) (e : P.r (b,i) (a,j)) :
    ∃ t, P.r (b,0) (a,t) := by
  by_cases c : s.colour i = s.colour j
  · exact ⟨j + -i, by simpa using (parallel H e c (-i)).1⟩
  · exact ⟨j - -i, by simpa using (reverse H e c (-i)).1⟩

/-- Explicit recovery of the partition from two cyclic indices and one bit.
For a single tour one uses the same starting tour for both arguments. -/
theorem encoded (H : Cycle s P) (a b : Fin r) (cover : ∀ i, i = a ∨ i = b) :
    ∃ C : Code q, ∀ x y, P.r x y ↔ decode s a C x y := by
  obtain ⟨d,hd⟩ := period H a
  by_cases link : ∃ t, P.r (b,0) (a,t)
  · obtain ⟨t,ht⟩ := link
    have same (x : Pos r q) : P.r x (a,align s a t x) := by
      rcases x with ⟨i,j⟩
      by_cases e : i = a
      · subst i
        simp [align]
      have ib := (cover i).resolve_left e
      subst i
      by_cases c : s.colour 0 = s.colour t
      · simpa [align,e,c] using (parallel H ht c j).1
      · simpa [align,e,c] using (reverse H ht c j).1
    refine ⟨(true,d,t), ?_⟩
    intro x y
    change _ ↔ (align s a t y - align s a t x).val % (d.val+1) = 0
    rw [← hd]
    exact ⟨fun h => P.iseqv.trans (P.iseqv.symm (same x)) (P.iseqv.trans h (same y)),
      fun h => P.iseqv.trans (same x) (P.iseqv.trans h (P.iseqv.symm (same y)))⟩
  · obtain ⟨e,he⟩ := period H b
    have ne : b ≠ a := fun h => link ⟨0, by rw [h]⟩
    refine ⟨(false,d,e), ?_⟩
    rintro ⟨x,i⟩ ⟨y,j⟩
    rcases cover x with rfl | rfl <;> rcases cover y with rfl | rfl
    · simpa [decode] using hd i j
    · simp only [decode, Bool.false_eq_true, ite_false, ne.symm, false_and, iff_false]
      exact fun h => link (start_meets H (P.iseqv.symm h))
    · simp only [decode, Bool.false_eq_true, ite_false, ne, false_and, iff_false]
      exact fun h => link (start_meets H h)
    · simpa [decode,ne] using he i j

/-- There are at most two choices of form, and at most q choices for
each piece of data within that form. -/
theorem count (s : Script q) (hr : 1 ≤ r) (hr' : r ≤ 2) :
    Nat.card {P : Pattern r q // Cycle s P} ≤ 2*q^2 := by
  let a : Fin r := ⟨0,hr⟩
  let b : Fin r := ⟨r-1,by omega⟩
  have cover (i : Fin r) : i = a ∨ i = b := by
    simp only [Fin.ext_iff, a, b]
    omega
  let f : {P : Pattern r q // Cycle s P} → Code q := fun x =>
    Classical.choose (encoded x.property a b cover)
  have hf (x : {P : Pattern r q // Cycle s P}) :
      ∀ i j, x.val.r i j ↔ decode s a (f x) i j :=
    Classical.choose_spec (encoded x.property a b cover)
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply Setoid.ext
    intro i j
    rw [hf x, hf y, e]
  simpa [Code, Nat.card_eq_fintype_card, sq] using Nat.card_le_card_of_injective f inj

theorem card (s : Script q) (hr : 1 ≤ r) (hr' : r ≤ 2) :
    Nat.card {P : Pattern r q // Cycle s P} ≤ if s.Bad then 2*q^2+1 else 1 := by
  split
  · exact (count s hr hr').trans (Nat.le_succ _)
  · rename_i good
    have : Subsingleton {P : Pattern r q // Cycle s P} := by
      constructor
      intro x y
      exact Subtype.ext (Setoid.ext fun i j =>
        (principal x.property good i j).trans (principal y.property good i j).symm)
    simpa using Nat.card_le_card_of_injective
      (fun _ : {P : Pattern r q // Cycle s P} => ()) (fun _ _ _ => Subsingleton.elim _ _)

end Six.NestCycles
