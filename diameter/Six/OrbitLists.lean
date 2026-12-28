import Six.OrbitPath
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! Counting the possible lists for one of the two matchings, paper.tex lines 610–615. -/

noncomputable section
open Equiv Finset Classical

namespace Six.OrbitLists

variable {α : Type*} {i : ℕ}

/-- The initial vertex is fixed, and the remaining vertices form ordered pairs
along edges of the first matching. -/
def Left (h : Perm α) {i : ℕ} (p : Fin (2*i+1) ↪ α) : Prop :=
  h (p 0) = p 0 ∧
    ∀ j : ℕ, ∀ hj : j < i, h (p ⟨2*j+1, by omega⟩) = p ⟨2*j+2, by omega⟩

variable {h : Perm α} {p : Fin (2*i+1) ↪ α}

private theorem left_edge (hh : h ^ 2 = 1) (hp : Left h p) (a : Fin (2*i+1))
    (ha : a ≠ 0) : ∃ b, b ≠ a ∧ h (p a) = p b := by
  have ha' : 0 < a.val := Nat.pos_of_ne_zero (fun e => ha (Fin.ext e))
  by_cases he : a.val % 2 = 0
  · let j := a.val / 2 - 1
    have hj : j < i := by dsimp [j]; omega
    have e := hp.2 j hj
    rw [show (⟨2*j+2, by omega⟩ : Fin (2*i+1)) = a by
      apply Fin.ext; change 2*j+2 = a.val; dsimp [j]; omega] at e
    refine ⟨⟨2*j+1, by omega⟩, ?_, ?_⟩
    · intro eq; have ne : 2*j+1 = a.val := congrArg Fin.val eq; dsimp [j] at ne; omega
    · rw [← e, ← Perm.mul_apply, ← sq, hh, Perm.one_apply]
  · have e := hp.2 (a.val / 2) (by omega)
    rw [show (⟨2*(a.val/2)+1, by omega⟩ : Fin (2*i+1)) = a by
      apply Fin.ext; change 2*(a.val/2)+1 = a.val; omega] at e
    refine ⟨_, ?_, e⟩
    intro eq
    have ne : 2*(a.val/2)+2 = a.val := congrArg Fin.val eq
    omega

/-- A fresh first vertex gives a fresh edge, since earlier vertices are
closed under the matching. -/
private theorem fresh_mate (hh : h ^ 2 = 1) (hp : Left h p) {x : α}
    (hx : h x ≠ x) (hn : x ∉ Set.range p) :
    h x ∉ Set.range (Fin.Embedding.snoc p hn) := by
  rintro ⟨a, ha⟩
  induction a using Fin.lastCases with
  | last =>
    erw [Fin.Embedding.snoc_last] at ha
    exact hx ha.symm
  | cast a =>
    rw [Fin.Embedding.snoc_castSucc] at ha
    apply hn
    have hm : h (p a) = x := by rw [ha, ← Perm.mul_apply, ← sq, hh, Perm.one_apply]
    by_cases he : a = 0
    · rw [he, hp.1] at hm
      exact ⟨0, hm⟩
    · obtain ⟨b, _, hb⟩ := left_edge hh hp a he
      exact ⟨b, hb.symm.trans hm⟩

private abbrev Rows (h : Perm α) (i : ℕ) := {p : Fin (2*i+1) ↪ α // Left h p}

private abbrev Extensions (h : Perm α) (i : ℕ) :=
  Σ p : Rows h i, {x : α // h x ≠ x ∧ x ∉ Set.range p.val}

private def extend (hh : h ^ 2 = 1) (w : Extensions h i) : Rows h (i+1) :=
  let q := Fin.Embedding.snoc (Fin.Embedding.snoc w.1.val w.2.property.2)
    (fresh_mate hh w.1.property w.2.property.1 w.2.property.2)
  have hi (j : Fin (2*i+1)) : q j.castSucc.castSucc = w.1.val j := by
    unfold q
    rw [Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_castSucc]
  have hx : q (Fin.last (2*i+1)).castSucc = w.2.val := by
    unfold q
    rw [Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last]
  have hy : q (Fin.last (2*i+2)) = h w.2.val := Fin.Embedding.snoc_last
  ⟨q, by
    constructor
    · change h (q (0 : Fin (2*i+1)).castSucc.castSucc) = q (0 : Fin (2*i+1)).castSucc.castSucc
      rw [hi]
      exact w.1.property.1
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with ht | hji
      · change h (q (⟨2*j+1, by omega⟩ : Fin (2*i+1)).castSucc.castSucc) =
          q (⟨2*j+2, by omega⟩ : Fin (2*i+1)).castSucc.castSucc
        rw [hi, hi]
        exact w.1.property.2 j ht
      · subst j
        change h (q (Fin.last (2*i+1)).castSucc) = q (Fin.last (2*i+2))
        rw [hx, hy]⟩

private def trim (q : Rows h (i+1)) : Extensions h i :=
  let p := Fin.Embedding.init (Fin.Embedding.init q.val)
  let x := q.val (Fin.last (2*i+1)).castSucc
  have hp : Left h p := ⟨q.property.1, fun j hj => q.property.2 j (by omega)⟩
  have he : h x = q.val (Fin.last (2*i+2)) := q.property.2 i (by omega)
  ⟨⟨p, hp⟩, ⟨x, by
    constructor
    · rw [he]
      intro eq
      have e : 2*i+2 = 2*i+1 := congrArg Fin.val (q.val.injective eq)
      omega
    · rintro ⟨j, hj⟩
      change q.val j.castSucc.castSucc = q.val (Fin.last (2*i+1)).castSucc at hj
      have e : j.val = 2*i+1 := congrArg Fin.val (q.val.injective hj)
      omega⟩⟩

private theorem ext_extensions {s t : Extensions h i} (hp : s.1.val = t.1.val)
    (hx : s.2.val = t.2.val) : s = t := by
  rcases s with ⟨p, x⟩
  rcases t with ⟨q, y⟩
  have eq : p = q := Subtype.ext hp
  subst q
  exact congrArg (Sigma.mk p) (Subtype.ext hx)

/-- Delete or append the final matched pair. -/
private def extensionEquiv (hh : h ^ 2 = 1) (i : ℕ) : Extensions h i ≃ Rows h (i+1) where
  toFun := extend hh
  invFun := trim
  left_inv w := by
    apply ext_extensions
    · change Fin.Embedding.init (Fin.Embedding.init
        (Fin.Embedding.snoc (Fin.Embedding.snoc w.1.val w.2.property.2)
          (fresh_mate hh w.1.property w.2.property.1 w.2.property.2))) = w.1.val
      rw [Fin.Embedding.init_snoc, Fin.Embedding.init_snoc]
    · change Fin.Embedding.snoc (Fin.Embedding.snoc w.1.val w.2.property.2)
        (fresh_mate hh w.1.property w.2.property.1 w.2.property.2)
        (Fin.last (2*i+1)).castSucc = w.2.val
      rw [Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last]
  right_inv q := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    change Fin.Embedding.snoc (Fin.Embedding.snoc (trim q).1.val (trim q).2.property.2)
        (fresh_mate hh (trim q).1.property (trim q).2.property.1 (trim q).2.property.2)
        j = q.val j
    induction j using Fin.lastCases with
    | last =>
      erw [Fin.Embedding.snoc_last]
      exact q.property.2 i (by omega)
    | cast j =>
      rw [Fin.Embedding.snoc_castSucc]
      induction j using Fin.lastCases with
      | last => erw [Fin.Embedding.snoc_last]; rfl
      | cast j => rw [Fin.Embedding.snoc_castSucc]; rfl

variable [Fintype α] [DecidableEq α]

private def fixed (h : Perm α) := univ.filter fun x => h x = x

private theorem card_fresh (hh : h ^ 2 = 1) (hp : Left h p) :
    Fintype.card {x : α // h x ≠ x ∧ x ∉ Set.range p} = Fintype.card α - (fixed h).card - 2*i := by
  let S := univ.image p
  have hS : S.card = 2*i+1 := by
    rw [show S = univ.image p by rfl, card_image_of_injective _ p.injective,
      card_univ, Fintype.card_fin]
  have hi : fixed h ∩ S = {p 0} := by
    ext x
    simp only [fixed, S, mem_inter, mem_filter, mem_univ, true_and, mem_image, mem_singleton]
    constructor
    · rintro ⟨hx, j, rfl⟩
      by_cases hj : j = 0
      · rw [hj]
      · obtain ⟨b, hb, e⟩ := left_edge hh hp j hj
        exact (hb (p.injective (e.symm.trans hx))).elim
    · rintro rfl
      exact ⟨hp.1, 0, rfl⟩
  have hu := card_union_add_card_inter (fixed h) S
  rw [hi, card_singleton, hS] at hu
  have he : (univ.filter fun x => h x ≠ x ∧ x ∉ Set.range p) = univ \ (fixed h ∪ S) := by
    ext x
    simp [fixed, S, Set.mem_range]
  rw [Fintype.card_subtype, he, card_sdiff_of_subset (subset_univ _), card_univ]
  omega

private theorem card_zero (h : Perm α) :
    Fintype.card (Rows h 0) = (fixed h).card := by
  let _ : Subsingleton (Fin (2*0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hc : Fintype.card {x : α // h x = x} = (fixed h).card := Fintype.card_subtype _
  rw [← hc]
  let f : Rows h 0 → {x : α // h x = x} := fun p => ⟨p.val 0, p.property.1⟩
  apply Fintype.card_of_bijective (f := f)
  constructor
  · intro p q e
    apply Subtype.ext
    apply Function.Embedding.ext
    intro a
    rw [Subsingleton.elim a 0]
    exact congrArg Subtype.val e
  · intro x
    let p : Fin (2*0+1) ↪ α := ⟨fun _ => x.val, fun _ _ _ => Subsingleton.elim _ _⟩
    exact ⟨⟨p, x.property, fun j hj => by omega⟩, rfl⟩

private theorem card_succ (hh : h ^ 2 = 1) (i : ℕ) :
    Fintype.card (Rows h (i+1)) =
      Fintype.card (Rows h i) * (Fintype.card α - (fixed h).card - 2*i) := by
  rw [← Fintype.card_congr (extensionEquiv hh i), Fintype.card_sigma]
  calc
    _ = ∑ _p : Rows h i, (Fintype.card α - (fixed h).card - 2*i) :=
      sum_congr rfl fun p _ => card_fresh hh p.property
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

/-- Moved letters occur in disjoint pairs. -/
private theorem twice_pairs (hh : h ^ 2 = 1) :
    Fintype.card α - (fixed h).card = 2 * ((Fintype.card α - (fixed h).card) / 2) := by
  let e := Fintype.equivFin α
  let lo := univ.filter fun x => e x < e (h x)
  let hi := univ.filter fun x => e (h x) < e x
  have he (x : α) : h (h x) = x := by rw [← Perm.mul_apply, ← sq, hh, Perm.one_apply]
  have hcard : lo.card = hi.card := by
    apply card_bij (fun x _ => h x)
    · intro x hx
      simpa [lo, hi, he] using hx
    · exact fun _ _ _ _ eq => h.injective eq
    · intro y hy
      exact ⟨h y, by simpa [lo, hi, he] using hy, he y⟩
  have hu : lo ∪ hi = univ \ fixed h := by
    ext x
    simp only [lo, hi, fixed, mem_union, mem_filter, mem_sdiff, mem_univ, true_and,
      ← ne_iff_lt_or_gt, ne_comm]
    exact e.injective.ne_iff
  have hd : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hx).2.not_gt (mem_filter.mp hy).2
  have H := card_union_of_disjoint hd
  rw [hu, card_sdiff_of_subset (subset_univ _), card_univ, hcard] at H
  omega

/-- The number of oriented lists satisfying the first matching constraints.
With f fixed letters and m moved pairs, it is f times 2^i times (m)_i. -/
theorem card_left (h : Perm α) (hh : h ^ 2 = 1) (i : ℕ) :
    Fintype.card {p : Fin (2*i+1) ↪ α // Left h p} =
      (univ.filter fun x => h x = x).card * 2 ^ i *
      ((Fintype.card α - (univ.filter fun x => h x = x).card) / 2).descFactorial i := by
  change Fintype.card (Rows h i) = (fixed h).card * 2 ^ i *
    ((Fintype.card α - (fixed h).card) / 2).descFactorial i
  induction i with
  | zero => rw [card_zero, pow_zero, Nat.descFactorial_zero, mul_one, mul_one]
  | succ i ih =>
    have e : Fintype.card α - (fixed h).card - 2*i =
        2 * ((Fintype.card α - (fixed h).card) / 2 - i) := by
      have := twice_pairs hh
      omega
    rw [card_succ hh, e, ih, Nat.descFactorial_succ, pow_succ]
    ring

end Six.OrbitLists
