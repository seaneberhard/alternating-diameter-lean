import Formation.Step24
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Embedding
import Mathlib.Logic.Equiv.Fin.Rotate
import Six.OrbitTransport

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/OrbitPath.lean -/
/-! Odd path components of two matchings, paper.tex lines 608–615. -/

namespace Six.OrbitPath

open Equiv

variable {α : Type*} {i : ℕ}

/-- A list of distinct vertices starting at the end fixed by the first matching.
Each nontrivial edge only needs to be specified in its forward direction. -/
structure IsPath (h k : Perm α) (p : Fin (2*i+1) ↪ α) : Prop where
  start : h (p 0) = p 0
  finish : k (p (Fin.last (2*i))) = p (Fin.last (2*i))
  left : ∀ j : ℕ, ∀ hj : j < i, h (p ⟨2*j+1, by omega⟩) = p ⟨2*j+2, by omega⟩
  right : ∀ j : ℕ, ∀ hj : j < i, k (p ⟨2*j, by omega⟩) = p ⟨2*j+1, by omega⟩

namespace IsPath

variable {h k : Perm α} {p q : Fin (2*i+1) ↪ α}

private theorem reverse_edge {s : Perm α} (hs : s ^ 2 = 1) {x y : α} (e : s x = y) :
    s y = x := by
  rw [← e, ← Perm.mul_apply, ← sq, hs, Perm.one_apply]

/-- The product first visits the even vertices in order. -/
theorem ascend (P : IsPath h k p) (j : ℕ) (hj : j ≤ i) :
    ((h * k) ^ j) (p 0) = p ⟨2*j, by omega⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), Perm.mul_apply,
        P.right j (by omega), P.left j (by omega)]
    rfl

private theorem back_left (P : IsPath h k p) (hh : h ^ 2 = 1) (j : ℕ) (hj : j ≤ i) :
    h (p ⟨2*j, by omega⟩) = p ⟨2*j-1, by omega⟩ := by
  cases j with
  | zero => exact P.start
  | succ j => exact reverse_edge hh (P.left j (by omega))

/-- It then visits the odd vertices in reverse order, returning to the start. -/
theorem descend (P : IsPath h k p) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1)
    (j : ℕ) (hj : j ≤ i) :
    ((h * k) ^ (i+j+1)) (p 0) = p ⟨2*(i-j)-1, by omega⟩ := by
  induction j with
  | zero =>
    rw [Nat.add_zero, pow_succ', Perm.mul_apply, P.ascend i le_rfl, Perm.mul_apply]
    change h (k (p (Fin.last (2*i)))) = _
    rw [P.finish]
    exact P.back_left hh i le_rfl
  | succ j ih =>
    rw [show i + j.succ + 1 = (i+j+1)+1 by omega, pow_succ', Perm.mul_apply,
        ih (by omega), Perm.mul_apply]
    let r := i - (j+1)
    have hr : r < i := by dsimp [r]; omega
    have he : (⟨2*(i-j)-1, by omega⟩ : Fin (2*i+1)) = ⟨2*r+1, by omega⟩ := by
      apply Fin.ext
      change 2*(i-j)-1 = 2*r+1
      dsimp [r]
      omega
    rw [he, reverse_edge hk (P.right r hr)]
    exact P.back_left hh r hr.le

theorem returns (P : IsPath h k p) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1) :
    ((h * k) ^ (2*i+1)) (p 0) = p 0 := by
  have hret := P.descend hh hk i le_rfl
  rw [← two_mul] at hret
  exact hret.trans (congrArg p (Fin.ext (by simp)))

/-- The cycle of the product through the initial vertex has exactly the path length. -/
theorem minimalPeriod (P : IsPath h k p) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1) :
    Function.minimalPeriod (h * k) (p 0) = 2*i+1 := by
  have hret : Function.IsPeriodicPt (h*k) (2*i+1) (p 0) := P.returns hh hk
  refine (hret.minimalPeriod_le (by omega)).antisymm ?_
  let r := Function.minimalPeriod (h*k) (p 0)
  have hr : 0 < r := hret.minimalPeriod_pos (by omega)
  have he : ((h*k)^r) (p 0) = p 0 := Function.iterate_minimalPeriod
  change 2*i+1 ≤ r
  by_contra! hlt
  by_cases hr' : r ≤ i
  · rw [P.ascend r hr'] at he
    have hn : 2*r = 0 := congrArg Fin.val (p.injective he)
    omega
  · have ht : r - (i+1) ≤ i := by omega
    have he' := P.descend hh hk (r-(i+1)) ht
    rw [show i+(r-(i+1))+1 = r by omega, he] at he'
    have hn : 0 = 2*(i-(r-(i+1)))-1 := congrArg Fin.val (p.injective he')
    omega

theorem dvd_orderOf (P : IsPath h k p) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1) :
    2*i+1 ∣ orderOf (h*k) := by
  rw [← P.minimalPeriod hh hk, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change ((h*k) ^ orderOf (h*k)) (p 0) = p 0
  rw [pow_orderOf_eq_one, Perm.one_apply]

/-- The time at which a given index is first visited. -/
def visit (a : Fin (2*i+1)) : ℕ :=
  if a.val % 2 = 0 then a.val / 2 else 2*i - a.val / 2

theorem pow_visit (P : IsPath h k p) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1)
    (a : Fin (2*i+1)) : ((h*k) ^ visit a) (p 0) = p a := by
  unfold visit
  split
  · rw [P.ascend _ (by omega)]
    exact congrArg p (Fin.ext (by simp only; omega))
  · let j := i - a.val / 2 - 1
    have hj : j ≤ i := by dsimp [j]; omega
    rw [show 2*i - a.val / 2 = i+j+1 by dsimp [j]; omega, P.descend hh hk j hj]
    apply congrArg p
    apply Fin.ext
    change 2*(i-j)-1 = a.val
    dsimp [j]
    omega

theorem pow_mem_range (P : IsPath h k p) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1)
    (j : ℕ) : ((h*k) ^ j) (p 0) ∈ Set.range p := by
  have hret : Function.IsPeriodicPt (h*k) (2*i+1) (p 0) := P.returns hh hk
  have hmod : ((h*k) ^ (j % (2*i+1))) (p 0) = ((h*k) ^ j) (p 0) :=
    hret.iterate_mod_apply j
  rw [← hmod]
  let t := j % (2*i+1)
  have ht : t < 2*i+1 := Nat.mod_lt _ (by omega)
  change ((h*k) ^ t) (p 0) ∈ Set.range p
  by_cases hs : t ≤ i
  · exact ⟨_, (P.ascend t hs).symm⟩
  · have e := P.descend hh hk (t - (i+1)) (by omega)
    rw [show i+(t-(i+1))+1 = t by omega] at e
    exact ⟨_, e.symm⟩

private theorem fixed_unique (P : IsPath h k p) (hh : h ^ 2 = 1)
    {x : α} (hx : x ∈ Set.range p) (hf : h x = x) : x = p 0 := by
  obtain ⟨a, rfl⟩ := hx
  by_cases he : a.val % 2 = 0
  · have e := P.back_left hh (a.val / 2) (by omega)
    rw [show (⟨2*(a.val/2), by omega⟩ : Fin (2*i+1)) = a by
        apply Fin.ext; change 2*(a.val/2) = a.val; omega, hf] at e
    have hs : a.val = 2*(a.val/2)-1 := congrArg Fin.val (p.injective e)
    apply congrArg p
    apply Fin.ext
    change a.val = 0
    omega
  · have e := P.left (a.val / 2) (by omega)
    rw [show (⟨2*(a.val/2)+1, by omega⟩ : Fin (2*i+1)) = a by
        apply Fin.ext; change 2*(a.val/2)+1 = a.val; omega, hf] at e
    have hs : a.val = 2*(a.val/2)+2 := congrArg Fin.val (p.injective e)
    omega

/-- An oriented path is determined by its initial vertex. -/
theorem eq_of_start_eq (P : IsPath h k p) (Q : IsPath h k q) (hh : h ^ 2 = 1)
    (hk : k ^ 2 = 1) (he : p 0 = q 0) : p = q := by
  apply Function.Embedding.ext
  intro a
  rw [← P.pow_visit hh hk a, ← Q.pow_visit hh hk a, he]

/-- Distinct oriented lists contributing to the factorial second moment have no
common vertex (paper.tex lines 610–615). -/
theorem disjoint (P : IsPath h k p) (Q : IsPath h k q) (hh : h ^ 2 = 1)
    (hk : k ^ 2 = 1) (hne : p ≠ q) : Disjoint (Set.range p) (Set.range q) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have ht : visit a ≤ 2*i+1 := by unfold visit; split <;> omega
  let r := 2*i+1 - visit a
  have e : ((h*k)^r) (p a) = p 0 := by
    rw [← P.pow_visit hh hk a, ← Perm.mul_apply, ← pow_add,
        show r + visit a = 2*i+1 from Nat.sub_add_cancel ht, P.returns hh hk]
  have hm : p 0 ∈ Set.range q := by
    rw [← e, ← hb, ← Q.pow_visit hh hk b, ← Perm.mul_apply, ← pow_add]
    apply Q.pow_mem_range hh hk
  exact hne (P.eq_of_start_eq Q hh hk (Q.fixed_unique hh hm P.start))

end IsPath

end Six.OrbitPath
end

section
/- Six/OrbitLists.lean -/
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
end
end

section
/- Six/OrbitCount.lean -/
/-!
# Simultaneous occurrence of short odd paths

The second factorial moment argument for the two involutions
(`paper.tex`, lines 608–615). We use a finite law whose mass at a conjugator
`v` is `p v`. The conclusion keeps the conjugator in the support of the law.
-/

noncomputable section
open Finset Classical

namespace Six.OrbitCount

variable {V : Type*} [Fintype V]

/-- The probability that the count vanishes is at most the relative variance. -/
theorem missing_le (p : V → ℝ) (X : V → ℕ) (μ δ : ℝ)
    (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hμ : 0 < μ) (hmean : ∑ v, p v * (X v : ℝ) = μ)
    (hfact : ∑ v, p v * ((X v : ℝ) * ((X v : ℝ) - 1)) ≤ (1 + δ) * μ ^ 2) :
    (∑ v, if X v = 0 then p v else 0) ≤ 1 / μ + δ := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hμ)
  calc
    _ ≤ ∑ v, p v * ((X v : ℝ) - μ) ^ 2 := by
      rw [sum_mul]
      refine sum_le_sum fun v _ => ?_
      by_cases hv : X v = 0
      · simp [hv]
      · rw [ite_eq_right hv, zero_mul]
        exact mul_nonneg (hp v) (sq_nonneg _)
    _ = (∑ v, p v * ((X v : ℝ) * ((X v : ℝ) - 1))) +
          (∑ v, p v * (X v : ℝ)) * (1 - 2 * μ) + (∑ v, p v) * μ ^ 2 := by
      rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    _ ≤ (1 + δ) * μ ^ 2 + μ * (1 - 2 * μ) + μ ^ 2 := by
      rw [hmean, ht, one_mul]
      exact add_le_add_left (add_le_add_left hfact _) _
    _ = _ := by field_simp; ring

/-- One draw from the original law works for all lengths in `J`.
The counts need not be independent. -/
theorem exists_all_positive_on (Good : V → Prop) (J : Finset ℕ) (p : V → ℝ) (X : ℕ → V → ℕ)
    (μ δ : ℕ → ℝ) (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hμ : ∀ j ∈ J, 0 < μ j)
    (hmean : ∀ j ∈ J, ∑ v, p v * (X j v : ℝ) = μ j)
    (hfact : ∀ j ∈ J, ∑ v, p v * ((X j v : ℝ) * ((X j v : ℝ) - 1)) ≤
      (1 + δ j) * μ j ^ 2)
    (hsmall : ∑ j ∈ J, (1 / μ j + δ j) < ∑ v, if Good v then p v else 0) :
    ∃ v, 0 < p v ∧ Good v ∧ ∀ j ∈ J, 0 < X j v := by
  by_contra h
  have hnn (v : V) (j : ℕ) (_ : j ∈ J) :
      0 ≤ if X j v = 0 then p v else 0 := by
    split
    · exact hp v
    · exact le_rfl
  have cover (v : V) : (if Good v then p v else 0) ≤ ∑ j ∈ J, if X j v = 0 then p v else 0 := by
    by_cases hg : Good v
    case neg => rw [ite_eq_right hg]; exact sum_nonneg (hnn v)
    rw [ite_eq_left hg]
    by_cases hv : 0 < p v
    · have H : ∃ j ∈ J, X j v = 0 := by
        by_contra H'
        exact h ⟨v, hv, hg, fun j hj => Nat.pos_of_ne_zero (fun h0 => H' ⟨j,hj,h0⟩)⟩
      obtain ⟨j, hj, h0⟩ := H
      simpa only [h0, ite_true] using single_le_sum (hnn v) hj
    · exact (le_of_not_gt hv).trans (sum_nonneg (hnn v))
  apply hsmall.not_ge
  calc
    (∑ v, if Good v then p v else 0) ≤ ∑ v, ∑ j ∈ J, if X j v = 0 then p v else 0 := sum_le_sum fun v _ => cover v
    _ = ∑ j ∈ J, ∑ v, if X j v = 0 then p v else 0 := sum_comm
    _ ≤ _ := sum_le_sum fun j hj =>
      missing_le p (X j) (μ j) (δ j) hp ht (hμ j hj) (hmean j hj) (hfact j hj)

theorem exists_all_positive (J : Finset ℕ) (p : V → ℝ) (X : ℕ → V → ℕ)
    (μ δ : ℕ → ℝ) (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hμ : ∀ j ∈ J, 0 < μ j)
    (hmean : ∀ j ∈ J, ∑ v, p v * (X j v : ℝ) = μ j)
    (hfact : ∀ j ∈ J, ∑ v, p v * ((X j v : ℝ) * ((X j v : ℝ) - 1)) ≤
      (1 + δ j) * μ j ^ 2)
    (hsmall : ∑ j ∈ J, (1 / μ j + δ j) < 1) :
    ∃ v, 0 < p v ∧ ∀ j ∈ J, 0 < X j v := by
  obtain ⟨v,hv,_,hall⟩ := exists_all_positive_on (fun _ => True) J p X μ δ hp ht hμ hmean hfact
    (by simpa [ht] using hsmall)
  exact ⟨v,hv,hall⟩

section Assignments

variable {A : Type*}

/-- Mass of an event in a finite weighted sample. -/
def event (p : V → ℝ) (P : V → Prop) : ℝ :=
  ∑ v, if P v then p v else 0

/-- Number of assignments realised by a particular conjugator. -/
def count (S : Finset A) (R : A → V → Prop) (v : V) : ℕ :=
  (S.filter fun a => R a v).card

theorem mean_count (p : V → ℝ) (S : Finset A) (R : A → V → Prop) :
    ∑ v, p v * (count S R v : ℝ) = ∑ a ∈ S, event p (R a) := by
  unfold event
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

omit [Fintype V] in
private theorem ordered_pairs (S : Finset A) (R : A → V → Prop) (v : V) (c : ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, if a ≠ b ∧ R a v ∧ R b v then c else 0) =
      c * ((count S R v : ℝ) * ((count S R v : ℝ) - 1)) := by
  calc
    _ = ∑ a ∈ S, if R a v then (count S R v : ℝ) * c - c else 0 := by
      refine sum_congr rfl fun a ha => ?_
      by_cases hra : R a v
      · rw [ite_eq_left hra]
        calc
          _ = ∑ b ∈ S, ((if R b v then c else 0) - (if a = b then c else 0)) := by
            refine sum_congr rfl fun b _ => ?_
            by_cases hab : a = b
            · subst b
              simp [hra]
            · simp [hab, hra]
          _ = _ := by
            rw [sum_sub_distrib, sum_ite_eq, ite_eq_left ha, ← sum_filter,
              sum_const, nsmul_eq_mul]
            rfl
      · simp [hra]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      unfold count
      ring

/-- The second factorial moment counts ordered pairs of distinct assignments. -/
theorem factorial_count (p : V → ℝ) (S : Finset A) (R : A → V → Prop) :
    (∑ v, p v * ((count S R v : ℝ) * ((count S R v : ℝ) - 1))) =
      ∑ a ∈ S, ∑ b ∈ S, event p (fun v => a ≠ b ∧ R a v ∧ R b v) := by
  unfold event
  simp_rw [← ordered_pairs S R]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun v _ => ?_
  by_cases h : a ≠ b ∧ R a v ∧ R b v <;> simp only [h, ite_false]

theorem factorial_count_le (p : V → ℝ) (S : Finset A) (R : A → V → Prop)
    {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → event p (fun v => R a v ∧ R b v) ≤ u) :
    ∑ v, p v * ((count S R v : ℝ) * ((count S R v : ℝ) - 1)) ≤ (S.card : ℝ) ^ 2 * u := by
  rw [factorial_count]
  calc
    _ ≤ ∑ _a ∈ S, ∑ _b ∈ S, u := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      by_cases hab : a = b
      · subst b
        simpa [event] using hu
      · simpa [hab] using h a ha b hb hab
    _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

end Assignments

/-- For each length, enumerate candidate ordered assignments of a path and
its preimage. The inputs bound single and simultaneous assignment probabilities.
The ratio `hi / lo²` accounts for the two factorial denominators and errors
in the tuple law. No estimates on the moments themselves are required. -/
theorem exists_assignments_on (Good : V → Prop) {A : ℕ → Type*} (J : Finset ℕ) (p : V → ℝ)
    (S : ∀ j, Finset (A j)) (R : ∀ j, A j → V → Prop) (lo hi : ℕ → ℝ)
    (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hne : ∀ j ∈ J, (S j).Nonempty) (hl : ∀ j ∈ J, 0 < lo j)
    (hu : ∀ j ∈ J, 0 ≤ hi j)
    (h1 : ∀ j ∈ J, ∀ a ∈ S j, lo j ≤ event p (R j a))
    (h2 : ∀ j ∈ J, ∀ a ∈ S j, ∀ b ∈ S j, a ≠ b →
      event p (fun v => R j a v ∧ R j b v) ≤ hi j)
    (hsmall : ∑ j ∈ J, (1 / ((S j).card * lo j) + (hi j / (lo j)^2 - 1)) < ∑ v, if Good v then p v else 0) :
    ∃ v, 0 < p v ∧ Good v ∧ ∀ j ∈ J, ∃ a ∈ S j, R j a v := by
  let X (j : ℕ) := count (S j) (R j)
  let μ (j : ℕ) := ∑ v, p v * (X j v : ℝ)
  let δ (j : ℕ) := hi j / (lo j)^2 - 1
  have hlow (j : ℕ) (hj : j ∈ J) : (S j).card * lo j ≤ μ j := by
    unfold μ X
    rw [mean_count]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (h1 j hj)
  have hpos (j : ℕ) (hj : j ∈ J) : 0 < (S j).card * lo j :=
    mul_pos (Nat.cast_pos.mpr (card_pos.mpr (hne j hj))) (hl j hj)
  have hμ (j : ℕ) (hj : j ∈ J) : 0 < μ j := lt_of_lt_of_le (hpos j hj) (hlow j hj)
  have hfact (j : ℕ) (hj : j ∈ J) :
      ∑ v, p v * ((X j v : ℝ) * ((X j v : ℝ) - 1)) ≤ (1 + δ j) * μ j ^ 2 := by
    refine (factorial_count_le p (S j) (R j) (hu j hj) (h2 j hj)).trans ?_
    have hjpos := hl j hj
    unfold δ
    rw [add_sub_cancel]
    calc
      _ = hi j / lo j ^ 2 * ((S j).card * lo j)^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos j hj).le (hlow j hj) 2)
        (div_nonneg (hu j hj) (sq_nonneg _))
  have hsum : ∑ j ∈ J, (1 / μ j + δ j) < ∑ v, if Good v then p v else 0 := by
    refine lt_of_le_of_lt (sum_le_sum ?_) hsmall
    intro j hj
    exact add_le_add_left (one_div_le_one_div_of_le (hpos j hj) (hlow j hj)) _
  obtain ⟨v, hv, hg, hall⟩ := exists_all_positive_on Good J p X μ δ hp ht hμ (fun _ _ => rfl)
    hfact hsum
  refine ⟨v, hv, hg, fun j hj => ?_⟩
  obtain ⟨a, ha⟩ := card_pos.mp (hall j hj)
  exact ⟨a, mem_filter.mp ha⟩

theorem exists_assignments {A : ℕ → Type*} (J : Finset ℕ) (p : V → ℝ)
    (S : ∀ j, Finset (A j)) (R : ∀ j, A j → V → Prop) (lo hi : ℕ → ℝ)
    (hp : ∀ v, 0 ≤ p v) (ht : ∑ v, p v = 1)
    (hne : ∀ j ∈ J, (S j).Nonempty) (hl : ∀ j ∈ J, 0 < lo j)
    (hu : ∀ j ∈ J, 0 ≤ hi j)
    (h1 : ∀ j ∈ J, ∀ a ∈ S j, lo j ≤ event p (R j a))
    (h2 : ∀ j ∈ J, ∀ a ∈ S j, ∀ b ∈ S j, a ≠ b →
      event p (fun v => R j a v ∧ R j b v) ≤ hi j)
    (hsmall : ∑ j ∈ J, (1 / ((S j).card * lo j) + (hi j / (lo j)^2 - 1)) < 1) :
    ∃ v, 0 < p v ∧ ∀ j ∈ J, ∃ a ∈ S j, R j a v := by
  obtain ⟨v,hv,_,hall⟩ := exists_assignments_on (fun _ => True) J p S R lo hi hp ht hne hl hu h1 h2
    (by simpa [ht] using hsmall)
  exact ⟨v,hv,hall⟩

section Paths

open Equiv OrbitPath OrbitLists

variable {α : Type*} {h : Perm α} {k i : ℕ}

/-- A single prescribed image of an injective tuple. -/
def maps (v : Perm α) (x y : Fin k ↪ α) : Prop :=
  ∀ t, v (x t) = y t

private def join (x y : Fin k ↪ α) (hd : Disjoint (Set.range x) (Set.range y)) :
    Fin (k+k) ↪ α :=
  finSumFinEquiv.symm.toEmbedding.trans
    (sumEmbeddingEquivProdEmbeddingDisjoint.symm ⟨(x,y), hd⟩)

private theorem maps_join {x y x' y' : Fin k ↪ α} {v : Perm α}
    (hx : Disjoint (Set.range x) (Set.range x'))
    (hy : Disjoint (Set.range y) (Set.range y'))
    (a : maps v x y) (b : maps v x' y') : maps v (join x x' hx) (join y y' hy) := by
  intro t
  change v (sumEmbeddingEquivProdEmbeddingDisjoint.symm ⟨(x,x'),hx⟩
    (finSumFinEquiv.symm t)) = sumEmbeddingEquivProdEmbeddingDisjoint.symm
      ⟨(y,y'),hy⟩ (finSumFinEquiv.symm t)
  cases finSumFinEquiv.symm t with
  | inl r => exact a r
  | inr r => exact b r

private theorem preimage_disjoint {x y x' y' : Fin k ↪ α} {v : Perm α}
    (a : maps v x y) (b : maps v x' y') (hy : Disjoint (Set.range y) (Set.range y')) :
    Disjoint (Set.range x) (Set.range x') := by
  apply Set.disjoint_left.mpr
  rintro z ⟨t, rfl⟩ ⟨s, he⟩
  exact Set.disjoint_left.mp hy ⟨t, (a t).symm⟩ ⟨s, by rw [← b, he]⟩

/-- Two prescriptions on disjoint images reduce to one prescription of
length `k+k`. If they cannot both occur, their joint mass vanishes. -/
theorem joint_le (p : V → ℝ) (v : V → Perm α) (hp : ∀ z, 0 ≤ p z)
    {u : ℝ} (hu : 0 ≤ u)
    (h2 : ∀ x y : Fin (k+k) ↪ α, event p (fun z => maps (v z) x y) ≤ u)
    {x y x' y' : Fin k ↪ α}
    (hd : ∀ z, maps (v z) x y → maps (v z) x' y' →
      Disjoint (Set.range y) (Set.range y')) :
    event p (fun z => maps (v z) x y ∧ maps (v z) x' y') ≤ u := by
  by_cases h0 : ∃ z, maps (v z) x y ∧ maps (v z) x' y'
  · obtain ⟨z, a, b⟩ := h0
    have hy := hd z a b
    have hx := preimage_disjoint a b hy
    refine le_trans ?_ (h2 (join x x' hx) (join y y' hy))
    unfold event
    refine sum_le_sum fun w _ => ?_
    by_cases hw : maps (v w) x y ∧ maps (v w) x' y'
    · rw [ite_eq_left hw, ite_eq_left (maps_join hx hy hw.1 hw.2)]
    · rw [ite_eq_right hw]
      split
      · exact hp w
      · exact le_rfl
  · have he (z : V) : ¬(maps (v z) x y ∧ maps (v z) x' y') := fun a => h0 ⟨z,a⟩
    simpa [event, he] using hu

/-- Shift the list by one place to put the fixed letter at the other end. -/
def rotate (x : Fin (2*i+1) ↪ α) : Fin (2*i+1) ↪ α :=
  (finRotate (2*i+1)).toEmbedding.trans x

theorem path_of_maps {x y : Fin (2*i+1) ↪ α} {v : Perm α}
    (hx : Left h x) (hy : Left h y) (hv : maps v (rotate x) y) :
    IsPath h (v*h*v⁻¹) y := by
  have hconj (t : Fin (2*i+1)) :
      (v*h*v⁻¹) (y t) = v (h (x (finRotate (2*i+1) t))) := by
    rw [← hv t, Perm.mul_apply, Perm.mul_apply, show ∀ z, v⁻¹ (v z) = z from fun z => v.symm_apply_apply z]
    rfl
  refine ⟨hy.1, ?_, hy.2, ?_⟩
  · rw [hconj]
    refine Eq.trans ?_ (hv _)
    change v (h (x (finRotate _ _))) = v (x (finRotate _ _))
    rw [finRotate_last, hx.1]
  · intro j hj
    rw [hconj]
    refine Eq.trans ?_ (hv _)
    change v (h (x (finRotate _ ⟨2*j, _⟩))) = v (x (finRotate _ ⟨2*j+1, _⟩))
    rw [finRotate_of_lt (show 2*j < 2*i by omega),
      finRotate_of_lt (show 2*j+1 < 2*i by omega), hx.2 j hj]

private abbrev Half (h : Perm α) (i : ℕ) := {x : Fin (2*i+1) ↪ α // Left h x}

private def prescribed (a : Half h i × Half h i) (v : Perm α) : Prop :=
  maps v (rotate a.1.val) a.2.val

private theorem prescribed_disjoint (hh : h^2 = 1) {v : Perm α}
    {a b : Half h i × Half h i} (hne : a ≠ b)
    (ha : prescribed a v) (hb : prescribed b v) :
    Disjoint (Set.range a.2.val) (Set.range b.2.val) := by
  have P := path_of_maps a.1.property a.2.property (v := v) ha
  have Q := path_of_maps b.1.property b.2.property (v := v) hb
  refine P.disjoint Q hh (by rw [conj_pow, hh, mul_one, mul_inv_cancel]) ?_
  intro he
  apply hne
  refine Prod.ext (Subtype.ext (Function.Embedding.ext fun t => ?_)) (Subtype.ext he)
  obtain ⟨s, rfl⟩ := (finRotate (2*i+1)).surjective t
  apply v.injective
  exact (ha s).trans ((congrArg (fun f : Fin (2*i+1) ↪ α => f s) he).trans (hb s).symm)

variable [Fintype α]

/-- Number of lists satisfying the constraints of the first matching. -/
def listCount (h : Perm α) (i : ℕ) : ℕ := Fintype.card (Half h i)

/-- Simultaneously realise all odd paths in the support of a tuple law.
Here `i` indexes paths of length `2*i+1` in vertices. The lower and upper
bounds respectively apply to one and two prescribed injective tuples.
The displayed sum is the finite error budget in line 615 of the paper. -/
theorem exists_paths_on (Good : V → Prop) (h : Perm α) (hh : h ^ 2 = 1) (I : Finset ℕ) (p : V → ℝ)
    (v : V → Perm α) (lo hi : ℕ → ℝ)
    (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hne : ∀ i ∈ I, 0 < listCount h i)
    (hl : ∀ i ∈ I, 0 < lo i) (hu : ∀ i ∈ I, 0 ≤ hi i)
    (h1 : ∀ i ∈ I, ∀ x y : Fin (2*i+1) ↪ α, lo i ≤ event p (fun z => maps (v z) x y))
    (h2 : ∀ i ∈ I, ∀ x y : Fin ((2*i+1)+(2*i+1)) ↪ α,
      event p (fun z => maps (v z) x y) ≤ hi i)
    (hsmall : ∑ i ∈ I, (1 / ((listCount h i : ℝ)^2 * lo i) + (hi i / (lo i)^2 - 1)) < ∑ z, if Good z then p z else 0) :
    ∃ z, 0 < p z ∧ Good z ∧ ∀ i ∈ I, ∃ y : Fin (2*i+1) ↪ α, IsPath h (v z*h*(v z)⁻¹) y := by
  let S (i : ℕ) := (univ : Finset (Half h i × Half h i))
  let R (i : ℕ) (a : Half h i × Half h i) (z : V) := prescribed a (v z)
  have hcard (i : ℕ) : (S i).card = listCount h i ^ 2 := by
    rw [show S i = univ from rfl, card_univ, Fintype.card_prod, sq]
    rfl
  have hn (i : ℕ) (hi' : i ∈ I) : (S i).Nonempty := by
    rw [← card_pos, hcard]
    exact pow_pos (hne i hi') _
  have herr : ∑ i ∈ I, (1 / ((S i).card * lo i) + (hi i / (lo i)^2 - 1)) < ∑ z, if Good z then p z else 0 := by
    simpa only [hcard, Nat.cast_pow] using hsmall
  have hR (i : ℕ) (hi' : i ∈ I) (a : Half h i × Half h i) (_ : a ∈ S i)
      (b : Half h i × Half h i) (_ : b ∈ S i) (hab : a ≠ b) :
      event p (fun z => R i a z ∧ R i b z) ≤ hi i :=
    joint_le p v hp (hu i hi') (h2 i hi') (x := rotate a.1.val) (y := a.2.val)
      (x' := rotate b.1.val) (y' := b.2.val) (fun _ => prescribed_disjoint hh hab)
  obtain ⟨z,hz,hg,hall⟩ := exists_assignments_on Good I p S R lo hi hp ht hn hl hu
    (fun i hi' a _ => h1 i hi' (rotate a.1.val) a.2.val) hR herr
  refine ⟨z, hz, hg, fun i hi' => ?_⟩
  obtain ⟨a,_,ha⟩ := hall i hi'
  exact ⟨a.2.val, path_of_maps a.1.property a.2.property ha⟩

theorem exists_paths (h : Perm α) (hh : h ^ 2 = 1) (I : Finset ℕ) (p : V → ℝ)
    (v : V → Perm α) (lo hi : ℕ → ℝ)
    (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hne : ∀ i ∈ I, 0 < listCount h i)
    (hl : ∀ i ∈ I, 0 < lo i) (hu : ∀ i ∈ I, 0 ≤ hi i)
    (h1 : ∀ i ∈ I, ∀ x y : Fin (2*i+1) ↪ α, lo i ≤ event p (fun z => maps (v z) x y))
    (h2 : ∀ i ∈ I, ∀ x y : Fin ((2*i+1)+(2*i+1)) ↪ α,
      event p (fun z => maps (v z) x y) ≤ hi i)
    (hsmall : ∑ i ∈ I, (1 / ((listCount h i : ℝ)^2 * lo i) + (hi i / (lo i)^2 - 1)) < 1) :
    ∃ z, 0 < p z ∧ ∀ i ∈ I, ∃ y : Fin (2*i+1) ↪ α, IsPath h (v z*h*(v z)⁻¹) y := by
  obtain ⟨v,hv,_,hall⟩ := exists_paths_on (fun _ => True) h hh I p v lo hi hp ht hne hl hu h1 h2
    (by simpa [ht] using hsmall)
  exact ⟨v,hv,hall⟩

end Paths

end Six.OrbitCount
end
end

section
/- Six/OrbitLCM.lean -/
/-!
Common multiples of prescribed cycle lengths, for paper.tex lines 505 and 610–615.
The full binomial estimate is already in Mathlib. To retain only the odd lengths,
restore one power of two, bounded by the largest length under consideration.
-/

namespace Six.OrbitLCM

variable {n s N : ℕ}

theorem lcmUpto_dvd_of_dvd (hdvd : ∀ j : ℕ, 0 < j → j ≤ s → j ∣ N) :
    Nat.lcmUpto s ∣ N := by
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro j hj
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
  exact hdvd j h₁ h₂

/-- The full estimate for the small blocks in the cycle exchange (line 505). -/
theorem pow_le_of_dvd (hN : 0 < N) (hdvd : ∀ j : ℕ, 0 < j → j ≤ s → j ∣ N) :
    2 ^ s ≤ (s + 1) * N :=
  (Chebyshev.two_pow_le_mul_lcmUpto s).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hN (lcmUpto_dvd_of_dvd hdvd)))

theorem lcmUpto_le_of_odd_dvd (hs : 0 < s) (hN : 0 < N)
    (hdvd : ∀ j : ℕ, Odd j → j ≤ s → j ∣ N) :
    Nat.lcmUpto s ≤ s * N := by
  refine le_trans (b := 2 ^ Nat.log 2 s * N) ?_
    (Nat.mul_le_mul_right N (Nat.pow_log_le_self 2 hs.ne'))
  apply Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) hN)
  apply lcmUpto_dvd_of_dvd
  intro j hj hjs
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hk : 2 ^ k ≤ s := (Nat.le_of_dvd hj (dvd_mul_right _ _)).trans hjs
  have hms : m ≤ s := (Nat.le_of_dvd hj (dvd_mul_left _ _)).trans hjs
  exact mul_dvd_mul (pow_dvd_pow 2 (Nat.le_log_of_pow_le (by decide) hk)) (hdvd m hm hms)

/-- The odd path bound of line 615, valid for every positive cutoff. -/
theorem pow_le_of_odd_dvd (hs : 0 < s) (hN : 0 < N)
    (hdvd : ∀ j : ℕ, Odd j → j ≤ s → j ∣ N) :
    2 ^ s ≤ s * (s + 1) * N := by
  rw [mul_comm s (s + 1), mul_assoc]
  exact (Chebyshev.two_pow_le_mul_lcmUpto s).trans
    (Nat.mul_le_mul_left _ (lcmUpto_le_of_odd_dvd hs hN hdvd))

private theorem sq_lt_pow (hs : 7 ≤ s) : s ^ 2 < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

/-- The logarithmic cutoff in line 615 already forces order above the cube
for every degree at least eight. For this step we use the stronger estimate
for the full least common multiple that holds from seven onwards. -/
theorem cube_lt_of_odd_dvd (hn : 8 ≤ n) (hs : 10 * Real.log n ≤ s) (hN : 0 < N)
    (hdvd : ∀ j : ℕ, Odd j → j ≤ s → j ∣ N) :
    n ^ 3 < N := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₇ : 7 ≤ s := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3)
      (show (2 : ℝ) ^ 3 ≤ n by exact_mod_cast hn)
    rw [Real.log_pow] at h
    norm_num at h
    have : (7 : ℝ) ≤ s := by linarith [Real.log_two_gt_d9]
    exact_mod_cast this
  have h₆ : (n ^ 3) ^ 2 < 2 ^ s := by
    suffices (n : ℝ) ^ 6 < 2 ^ s by
      rw [← pow_mul]
      exact_mod_cast this
    apply (Real.log_lt_log_iff (pow_pos hn₀ _) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    norm_num
    have hs₀ : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    linarith [mul_lt_mul_of_pos_left Real.log_two_gt_d9 hs₀]
  have hpow : 2 ^ s ≤ s * N :=
    (Chebyshev.two_pow_le_lcmUpto h₇).trans (lcmUpto_le_of_odd_dvd (by omega) hN hdvd)
  by_contra! h
  have hle := hpow.trans (Nat.mul_le_mul_left s h)
  rcases le_total s (n ^ 3) with hsmall | hlarge
  · rw [sq] at h₆
    exact h₆.not_ge (hle.trans (Nat.mul_le_mul_right _ hsmall))
  · have hsq := sq_lt_pow h₇
    rw [sq] at hsq
    exact hsq.not_ge (hle.trans (Nat.mul_le_mul_left _ hlarge))

end Six.OrbitLCM
end

section
/- Six/OrbitPower.lean -/
/-!
# Counting short cycles of the product of two involutions

The endpoint count of paper.tex, lines 617–622, also used at 1055 and 3198.
On an orbit of length j a point fixed by either reflection corresponds to
a visit to a specified point during two laps, with parity recording the
reflection. This counts an isolated point twice, as required.
-/
namespace Six.OrbitPower

open Equiv Finset Function

variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def layer (g : Perm α) (j : ℕ) :=
  univ.filter fun x => minimalPeriod g x = j

omit [DecidableEq α] in
private theorem periodic (g : Perm α) (x : α) : x ∈ periodicPts g := by
  rw [injective_iff_periodicPts_eq_univ.mp g.injective]
  trivial

omit [DecidableEq α] in
private theorem fixes (g : Perm α) (j : ℕ) (x : α) (hx : x ∈ layer g j) :
    (g ^ j) x = x := by
  rw [← (mem_filter.mp hx).2, Perm.coe_pow]
  exact isPeriodicPt_minimalPeriod g x

private theorem two_laps (g h : Perm α) (j : ℕ) (x : α) (hx : x ∈ layer g j) :
    (∑ t ∈ range (2*j), if (g ^ t) x = h x then (1:ℕ) else 0) ≤ 2 := by
  have hj := (mem_filter.mp hx).2
  have once : (∑ t ∈ range j, if (g ^ t) x = h x then (1:ℕ) else 0) ≤ 1 := by
    rw [sum_boole, Nat.cast_id, card_le_one]
    intro a ha b hb
    obtain ⟨ha, ea⟩ := mem_filter.mp ha
    obtain ⟨hb, eb⟩ := mem_filter.mp hb
    have hax := mem_range.mp ha
    have hbx := mem_range.mp hb
    rw [← hj] at hax hbx
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod hax hbx).mp
    simpa only [Perm.coe_pow] using ea.trans eb.symm
  rw [two_mul, sum_range_add]
  simp only [add_comm j]
  have rep (i : ℕ) : (g ^ (i + j)) x = (g ^ i) x := by
    rw [pow_add, Perm.mul_apply, fixes g j x hx]
  simp only [rep]
  exact Nat.add_le_add once once

private theorem pair_sum (f : ℕ → ℕ) (j : ℕ) :
    (∑ t ∈ range (2*j), f t) = ∑ i ∈ range j, (f (2*i) + f (2*i+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, Nat.add_assoc]

omit [Fintype α] [DecidableEq α] in
private theorem rotate (g h : Perm α) (hgh : g * h * g = h) (i : ℕ) :
    g ^ i * h * g ^ i = h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    conv_lhs => rhs; rw [← pow_succ, pow_succ']
    rw [mul_assoc (g^i) g h, ← mul_assoc _ g (g^i),
        mul_assoc (g^i) (g*h) g, hgh, ih]

private theorem compare (g h b : Perm α) (hgh : g * h * g = h) (j i r : ℕ)
    (hb : ∀ x, b x = x → (g ^ r) x = h x) :
    ((layer g j).filter fun x => b x = x).card ≤
      ((layer g j).filter fun y => (g ^ (2*i + r)) y = h y).card := by
  apply card_le_card_of_injOn (⇑((g ^ i)⁻¹)) _ (g ^ i)⁻¹.injective.injOn
  intro x hx
  obtain ⟨hx, hbx⟩ := mem_filter.mp hx
  have hinv : (g ^ i) ((g ^ i)⁻¹ x) = x := (g ^ i).apply_symm_apply _
  have hshift : ∀ y, minimalPeriod g ((g ^ i) y) = minimalPeriod g y := by
    intro y
    rw [Perm.coe_pow]
    exact minimalPeriod_apply_iterate (periodic g y) i
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [← hshift, hinv]
    exact (mem_filter.mp hx).2
  · rw [show 2*i + r = (i+r) + i by omega, pow_add, Perm.mul_apply, hinv,
        pow_add, Perm.mul_apply, hb x hbx]
    simpa only [Perm.mul_apply, hinv] using
      congrArg (fun p : Perm α => p ((g ^ i)⁻¹ x)) (rotate g h hgh i)



private noncomputable def ends (g b : Perm α) (j : ℕ) :=
  ((layer g j).filter fun x => b x = x).card

/-- Each cycle has at most two ends, counted with multiplicity. -/
private theorem ends_le (h k : Perm α) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1) (j : ℕ) :
    j * (ends (h*k) h j + ends (h*k) k j) ≤ 2 * (layer (h*k) j).card := by
  let g := h * k
  have hgh : g * h * g = h := by
    unfold g
    rw [mul_assoc (h*k) h (h*k), ← mul_assoc h h k, ← sq, hh, one_mul,
      mul_assoc, ← sq, hk, mul_one]
  let f := fun t : ℕ => ((layer g j).filter fun y => (g ^ t) y = h y).card
  calc
    _ = ∑ _i ∈ range j, (ends g h j + ends g k j) := by simp [g]
    _ ≤ ∑ t ∈ range (2*j), f t := by
        rw [pair_sum]
        refine sum_le_sum fun i _ => Nat.add_le_add ?_ ?_
        · exact compare g h h hgh j i 0 (by intro x hx; simp [hx])
        · exact compare g h k hgh j i 1 (by intro x hx; simp [g, Perm.mul_apply, hx])
    _ = ∑ y ∈ layer g j, ∑ t ∈ range (2*j),
          if (g ^ t) y = h y then (1:ℕ) else 0 := by
        rw [sum_comm]
        simp [f]
    _ ≤ ∑ _y ∈ layer g j, 2 := sum_le_sum fun y hy => two_laps g h j y hy
    _ = _ := by simp [g, mul_comm]

private theorem sum_ends (g b : Perm α) :
    (∑ j ∈ Icc 1 (Fintype.card α), ends g b j) = (univ.filter fun x => b x = x).card := by
  have rearrange (j : ℕ) : ends g b j =
      ((univ.filter fun x => b x = x).filter fun x => minimalPeriod g x = j).card := by
    unfold ends layer
    congr 1
    ext
    simp [and_comm]
  simp_rw [rearrange]
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  exact filter_true_of_mem fun x _ =>
    mem_Icc.mpr ⟨minimalPeriod_pos_of_mem_periodicPts (periodic g x), minimalPeriod_le_card⟩


omit [Fintype α] [DecidableEq α] in
theorem conjugate_involution (h v : Perm α) (hh : h ^ 2 = 1) :
    (v * h * v⁻¹) ^ 2 = 1 := by
  rw [sq, mul_assoc, ← mul_assoc v⁻¹, inv_mul_cancel_left, ← mul_assoc, mul_assoc v h h,
    ← sq, hh, mul_one, mul_inv_cancel]

private theorem short_ends (h k : Perm α) (D : ℕ) (hh : h ^ 2 = 1) (hk : k ^ 2 = 1)
    (hfk : (univ.filter fun x => h x = x).card ≤ (univ.filter fun x => k x = x).card)
    (hD : 2 * Fintype.card α < (D+1)*(univ.filter fun x => h x = x).card) :
    (univ.filter fun x => h x = x).card < ∑ j ∈ Icc 1 D, (ends (h*k) h j + ends (h*k) k j) := by
  let U := Icc 1 (Fintype.card α)
  let W := Icc 1 D
  let e := fun j => ends (h*k) h j + ends (h*k) k j
  have long : (∑ j ∈ U \ W, e j) < (univ.filter fun x => h x = x).card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (D+1))
    refine lt_of_le_of_lt ?_ hD
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ U \ W, 2 * (layer (h*k) j).card := by
          refine sum_le_sum fun j hj => le_trans (Nat.mul_le_mul_right _ ?_) (ends_le h k hh hk j)
          have lo := (mem_Icc.mp (mem_sdiff.mp hj).1).1
          exact Nat.lt_of_not_ge fun hj' => (mem_sdiff.mp hj).2 (mem_Icc.mpr ⟨lo, hj'⟩)
      _ ≤ 2 * Fintype.card α := by
          rw [← mul_sum]
          apply Nat.mul_le_mul_left
          unfold layer
          rw [sum_card_fiberwise_eq_card_filter]
          exact card_le_univ _
  have all : (∑ j ∈ U, e j) = (univ.filter fun x => h x = x).card +
      (univ.filter fun x => k x = x).card := by
    unfold e U
    rw [sum_add_distrib, sum_ends, sum_ends]
  have part : (∑ j ∈ U \ W, e j) + (∑ j ∈ U ∩ W, e j) = ∑ j ∈ U, e j :=
    by rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have small : (∑ j ∈ U ∩ W, e j) ≤ ∑ j ∈ W, e j := sum_le_sum_of_subset (inter_subset_right)
  change _ < ∑ j ∈ W, e j
  omega



/-- The short powers of a product of two conjugate involutions collectively
fix many points, weighted by reciprocal exponents. -/
theorem short_sum (h v : Perm α) (D : ℕ) (hh : h ^ 2 = 1)
    (hD : 2 * Fintype.card α < (D+1)*(univ.filter fun x => h x = x).card) :
    (((univ.filter fun x => h x = x).card : ℝ) / 2) <
      ∑ j ∈ Icc 1 D, (((univ.filter fun x => ((h * (v * h * v⁻¹)) ^ j) x = x).card : ℝ) / (j : ℝ)) := by
  let k := v * h * v⁻¹
  have hfk : (univ.filter fun x => h x = x).card ≤ (univ.filter fun x => k x = x).card := by
    refine card_le_card_of_injOn v ?_ v.injective.injOn
    intro x hx
    obtain ⟨_, hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, by simp [k, Perm.mul_apply, hx]⟩
  have H := short_ends h k D hh (conjugate_involution h v hh) hfk hD
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  have H' : ((univ.filter fun x => h x = x).card : ℝ) <
      ∑ j ∈ Icc 1 D, ((ends (h*k) h j + ends (h*k) k j : ℕ) : ℝ) := by exact_mod_cast H
  refine H'.trans_le ?_
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have pj : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  rw [div_mul_eq_mul_div, le_div_iff₀ pj, mul_comm, mul_comm _ (2:ℝ)]
  have hsub : layer (h*k) j ⊆ univ.filter (fun x => ((h*k)^j) x = x) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _, fixes _ _ _ hx⟩
  exact_mod_cast (ends_le h k hh (conjugate_involution h v hh) j).trans
    (Nat.mul_le_mul_left 2 (card_le_card hsub))
end Six.OrbitPower
end

section
/- Six/OrbitLaw.lean -/
/-! The common tuple law used for the two involutions, paper.tex lines
608–615, 1055, 1179 and 3217–3224. -/

open Equiv Finset Real
open Six.OrbitCount Six.OrbitPath

namespace Six.OrbitLaw

variable {α V : Type*} [Fintype α] [Fintype V]

def Marginals (p : V → ℝ) (g : V → Perm α) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ j ≤ 2*s, ∀ x y : Fin j ↪ α,
    (1-δ) / ((Fintype.card α).descFactorial j : ℝ) ≤ event p (fun z => maps (g z) x y) ∧
    event p (fun z => maps (g z) x y) ≤ (1+δ) / ((Fintype.card α).descFactorial j : ℝ)

/-- The indices of the odd paths in the paper. Index zero is redundant. -/
def indices (s : ℕ) : Finset ℕ := Icc 1 ((s-1)/2)

theorem mem_indices {s i : ℕ} (hi : i ∈ indices s) : 2*i+1 ≤ s := by
  obtain ⟨_, _⟩ := mem_Icc.mp hi
  omega

theorem card_indices (s : ℕ) : (indices s).card ≤ s := by
  simp only [indices, Nat.card_Icc]
  omega

theorem order_of_paths {h v : Perm α} {s : ℕ} (hn : 8 ≤ Fintype.card α)
    (hs : 10 * log (Fintype.card α) ≤ s) (hh : h ^ 2 = 1)
    (paths : ∀ i ∈ indices s, ∃ y : Fin (2*i+1) ↪ α, IsPath h (v*h*v⁻¹) y) :
    Fintype.card α ^ 3 < orderOf (h * (v*h*v⁻¹)) := by
  classical
  apply OrbitLCM.cube_lt_of_odd_dvd hn hs (orderOf_pos _)
  intro j hj hjs
  obtain ⟨i,rfl⟩ := hj
  by_cases hi : i = 0
  · simp [hi]
  obtain ⟨y,hy⟩ := paths i (mem_Icc.mpr ⟨by omega, by omega⟩)
  exact hy.dvd_orderOf hh (OrbitPower.conjugate_involution h v hh)

end Six.OrbitLaw
end

section
/- Six/OrbitCutoff.lean -/
/-! Explicit cutoff estimates for the two-involution path count, paper.tex
lines 608–615, at the fixed-letter thresholds used for exponent 6.22. -/

namespace Six.OrbitCutoff

open Real

private theorem absorb {x : ℝ} (hx : 0 < x) (hn : 10^12 ≤ log x) :
    16 * (⌈10 * log x⌉₊ : ℝ) < x ^ (0.005 : ℝ) := by
  have hlog : 0 ≤ log x := by linarith only [hn]
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 10 * log x by positivity)
  have hexp : log x / 400 ≤ exp (log x / 400) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ < (log x / 400)^2 := by
      linarith only [hn, hceil, mul_le_mul_of_nonneg_right hn hlog]
    _ ≤ exp (log x / 400)^2 := pow_le_pow_left₀ (by positivity) hexp 2
    _ = _ := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hx]
      congr 1
      push_cast
      ring

/-- All size conditions for the first two factorial moments hold at the
same degree. The hypotheses allow the full interval of fixed-letter counts. -/
theorem cutoff (n f : ℕ) (hn : (10^12 : ℝ) ≤ Real.log n)
    (hf : (n : ℝ) ^ (0.5054 : ℝ) ≤ f) (hf' : (f : ℝ) ≤ (n : ℝ) ^ (0.808 : ℝ)) :
    let s := ⌈10 * Real.log n⌉₊
    let δ := (n : ℝ) ^ (-0.005 : ℝ)
    0 < δ ∧ δ ≤ 1/8 ∧ 16 * (s : ℝ) * δ < 1 ∧ (n : ℝ) ≤ δ * (f : ℝ)^2 ∧
    (2 * (s : ℝ))^2 ≤ δ * n ∧ s * (f+1+s) ≤ n ∧ 2*s+2 ≤ n ∧
    8 ≤ n ∧ 1 / (n : ℝ) ≤ δ := by
  let s := ⌈10 * Real.log n⌉₊
  let X := (n : ℝ) ^ (0.005 : ℝ)
  let Y := (n : ℝ) ^ (0.808 : ℝ)
  have hn₀ : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    norm_num [hz] at hn
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have one : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn₀
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hs : 1 ≤ (s : ℝ) := by
    have hs' : 10 * Real.log n ≤ (s : ℝ) := Nat.le_ceil _
    linarith only [hn, hs']
  have hsX : 16 * (s : ℝ) < X := absorb hp hn
  have hXY : X ≤ Y := Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have hXn : X ≤ (n : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have hmul : X * Y ≤ (n : ℝ) := by
    unfold X Y
    rw [← Real.rpow_add hp]
    conv_rhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have hi : (n : ℝ) ^ (-0.005 : ℝ) = 1 / X := by
    rw [Real.rpow_neg hp.le, one_div]
  change 0 < (n : ℝ) ^ (-0.005 : ℝ) ∧ _
  rw [hi]
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith only [hsX, hs]),
    ?_, ?_, ?_, ?_, ?_, ?_, one_div_le_one_div_of_le hX hXn⟩
  · rw [← mul_div_assoc, mul_one, div_lt_iff₀ hX, one_mul]
    exact hsX
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hX]
    calc
      _ ≤ ((n : ℝ) ^ (0.5054 : ℝ)) ^ 2 := by
        unfold X
        rw [sq, ← Real.rpow_add hp]
        calc
          _ = (n : ℝ) ^ ((1:ℝ) + 0.005) := by rw [Real.rpow_add hp, Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one (by norm_num)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hf 2
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hX]
    calc
      _ ≤ X^2 * X := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hsX, hs]) 2) hX.le
      _ = (n : ℝ)^((0.005:ℝ) + 0.005 + 0.005) := by
        rw [sq, Real.rpow_add hp, Real.rpow_add hp]
      _ ≤ _ := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  · have hu : (f : ℝ) + 1 + s ≤ 3 * Y := by
      change (f : ℝ) ≤ Y at hf'
      linarith only [hf', hs, hsX, hXY]
    have hsn : (s : ℝ) * (f+1+(s : ℝ)) ≤ (n : ℝ) := by
      calc
        _ ≤ (s : ℝ) * (3 * Y) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = (3 * s) * Y := by ring
        _ ≤ X * Y := mul_le_mul_of_nonneg_right (by linarith only [hsX, hs]) hY.le
        _ ≤ _ := hmul
    exact_mod_cast hsn
  · have hsn : 2 * (s : ℝ) + 2 ≤ n := by linarith only [hsX, hs, hXn]
    exact_mod_cast hsn
  · have hsn : (8 : ℝ) ≤ n := by linarith only [hsX, hs, hXn]
    exact_mod_cast hsn

end Six.OrbitCutoff
end

section
/- Six/OrbitAccuracy.lean -/
/-!
# Quantitative accuracy for the odd path experiment

In `paper.tex`, lines 610–615, the tuple law is accurate through twice the
longest path. We separate a common relative error parameter from the
arithmetical conditions on the degree, the cutoff and the fixed letters.
-/

noncomputable section
open Equiv Finset Classical

namespace Six.OrbitAccuracy

open OrbitCount OrbitPath OrbitLists

/-- Bernoulli's inequality with the smallest factor in a falling factorial. -/
theorem scaled_desc_lower (n c m k : ℕ) (e : ℝ) (hn : 0 < n)
    (hloss : (k : ℝ) * ((n : ℝ) - c * ((m + 1 - k : ℕ) : ℝ)) ≤ e * n) :
    (1-e) * (n : ℝ)^k ≤ (c : ℝ)^k * (m.descFactorial k : ℝ) := by
  let a := (c : ℝ) * ((m + 1 - k : ℕ) : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : 0 ≤ a := by unfold a; positivity
  have h : 1-e ≤ 1 + k * (a / n - 1) := by
    change (k : ℝ) * ((n : ℝ) - a) ≤ e * n at hloss
    field_simp
    linarith only [hloss]
  have hpow := h.trans (one_add_mul_sub_le_pow (by linarith [div_nonneg ha hn'.le] :
    (-1 : ℝ) ≤ a / n) k)
  rw [div_pow, le_div_iff₀ (pow_pos hn' _)] at hpow
  refine hpow.trans ?_
  unfold a
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_sub_le_descFactorial m k)
    (by positivity)

/-- At twice the tuple length, the factorial denominator still retains a
proportion at least `1-e` of the total number of lists. -/
theorem desc_lower (n k : ℕ) (e : ℝ) (hn : 0 < n)
    (hk : (k : ℝ)^2 ≤ e * n) :
    (1-e) * (n : ℝ)^k ≤ (n.descFactorial k : ℝ) := by
  have hd : (n : ℝ) - ((n + 1 - k : ℕ) : ℝ) ≤ k := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ k + (n + 1 - k) by omega)
  have hh := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k)
  simpa only [Nat.cast_one, one_pow, one_mul] using
    scaled_desc_lower n 1 n k e hn (by
      rw [Nat.cast_one, one_mul]
      exact hh.trans (by rw [← sq]; exact hk))

/-- The count of possible lists for a single matching is at least half
of the simple estimate `f * n^i`. -/
theorem count_lower {n f i : ℕ} (hn : 0 < n)
    (hi : 2*i*(f+1+2*i) ≤ n) :
    (f : ℝ) * (n : ℝ)^i / 2 ≤
      ((f * 2 ^ i * ((n-f)/2).descFactorial i : ℕ) : ℝ) := by
  let m := (n-f)/2
  have hd : (n : ℝ) - 2 * ((m + 1 - i : ℕ) : ℝ) ≤ (f+1+2*i : ℕ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ f+1+2*i + 2*(m+1-i) by unfold m; omega)
  have h := scaled_desc_lower n 2 m i (1/2) hn (by
    rw [Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg i)).trans ?_
    have h' : 2 * (i : ℝ) * (f+1+2*i : ℕ) ≤ n := by exact_mod_cast hi
    linarith only [h'])
  rw [Nat.cast_ofNat] at h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  change _ ≤ (f : ℝ) * 2^i * (m.descFactorial i : ℝ)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg f)]

private theorem pow_cube_lower {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/8) :
    1 + e ≤ (1+8*e) * (1-e)^3 := by
  have h : 1 - 3*e ≤ (1-e)^3 := by
    have hb := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1-e by linarith) 3
    norm_num at hb
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+8*e))
  nlinarith

private theorem tuple_length_le {n k : ℕ} {e : ℝ} (he' : e ≤ 1/8)
    (hk : ((k+k : ℕ) : ℝ)^2 ≤ e*n) : k ≤ n := by
  have hsq : (k+k)^2 ≤ n := by
    have : ((k+k : ℕ) : ℝ)^2 ≤ n := hk.trans (by
      simpa using mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith) (Nat.cast_nonneg n))
    exact_mod_cast this
  nlinarith

theorem single_positive {n k : ℕ} {e : ℝ} (he' : e ≤ 1/8)
    (hk : ((k+k : ℕ) : ℝ)^2 ≤ e*n) :
    0 < (1-e) / (n.descFactorial k : ℝ) :=
  div_pos (by linarith) (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (tuple_length_le he' hk)))

/-- Bound the excess of the joint probability over the product. -/
theorem ratio_error {n k : ℕ} {e : ℝ} (hn : 0 < n) (he : 0 ≤ e) (he' : e ≤ 1/8)
    (hk : ((k+k : ℕ) : ℝ)^2 ≤ e*n) :
    (1+e)/(n.descFactorial (k+k) : ℝ) / ((1-e)/(n.descFactorial k : ℝ))^2 - 1 ≤ 8*e := by
  have hD := desc_lower n (k+k) e hn hk
  have hle : (n.descFactorial k : ℝ) ≤ (n : ℝ)^k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hsingle : 0 < (n.descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (tuple_length_le he' hk))
  have hdouble : 0 < (n.descFactorial (k+k) : ℝ) :=
    lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hD
  rw [sub_le_iff_le_add, add_comm (8*e), div_le_iff₀ (sq_pos_of_pos (single_positive he' hk)),
    div_pow, ← mul_div_assoc, div_le_div_iff₀ hdouble (sq_pos_of_pos hsingle)]
  calc
    _ ≤ (1+e) * ((n : ℝ)^k)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hsingle.le hle 2) (by positivity)
    _ ≤ (1+8*e) * (1-e)^3 * ((n : ℝ)^k)^2 :=
      mul_le_mul_of_nonneg_right (pow_cube_lower he he') (sq_nonneg _)
    _ = (1+8*e) * (1-e)^2 * ((1-e) * (n : ℝ)^(k+k)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The reciprocal mean is small as soon as the square of the fixed-set
size dominates the degree. -/
theorem reciprocal_error {n f i C : ℕ} {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/8)
    (hf : (n : ℝ) ≤ e * (f : ℝ)^2)
    (hk : (((2*i+1)+(2*i+1) : ℕ) : ℝ)^2 ≤ e*n)
    (hC : 0 < C) (hcount : (f : ℝ) * (n : ℝ)^i / 2 ≤ C) :
    1 / ((C : ℝ)^2 * ((1-e)/(n.descFactorial (2*i+1) : ℝ))) ≤ 8*e := by
  have hsingle : 0 < (n.descFactorial (2*i+1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (tuple_length_le he' hk))
  have hc : ((f : ℝ)*(n : ℝ)^i / 2)^2 ≤ (C : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hcount 2
  rw [div_le_iff₀ (mul_pos (by positivity) (single_positive he' hk)),
    ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hsingle, one_mul]
  calc
    _ ≤ (n : ℝ)^(2*i+1) := by exact_mod_cast Nat.descFactorial_le_pow n (2*i+1)
    _ = (n : ℝ) * ((n : ℝ)^i)^2 := by rw [pow_succ', mul_comm 2, pow_mul]
    _ ≤ e * (f : ℝ)^2 * ((n : ℝ)^i)^2 :=
      mul_le_mul_of_nonneg_right hf (sq_nonneg _)
    _ = 8*e * ((((f : ℝ)*(n : ℝ)^i / 2)^2) * (1/2)) := by ring
    _ ≤ 8*e * ((C : ℝ)^2 * (1/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by norm_num)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
      (sq_nonneg _)) (by positivity)

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V]

/-- A finite form of the simultaneous odd path estimate. The relative
error `e` can be enlarged to cover the factorial correction and `n/f²`.
Both tuple estimates concern the same law on conjugators. -/
theorem exists_paths_of_accuracy (h : Perm α) (hh : h^2 = 1)
    (I : Finset ℕ) (p : V → ℝ) (v : V → Perm α)
    {n f : ℕ} {e : ℝ} (hdeg : Fintype.card α = n)
    (hfix : (univ.filter fun x => h x = x).card = f)
    (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hn : 0 < n) (he : 0 ≤ e) (he' : e ≤ 1/8) (hsmall : 16 * I.card * e < 1)
    (hf : (n : ℝ) ≤ e * (f : ℝ)^2)
    (hsize : ∀ i ∈ I, 2*i*(f+1+2*i) ≤ n)
    (hd : ∀ i ∈ I, (((2*i+1)+(2*i+1) : ℕ) : ℝ)^2 ≤ e*n)
    (h1 : ∀ i ∈ I, ∀ x y : Fin (2*i+1) ↪ α,
      (1-e)/(n.descFactorial (2*i+1) : ℝ) ≤ event p (fun z => maps (v z) x y))
    (h2 : ∀ i ∈ I, ∀ x y : Fin ((2*i+1)+(2*i+1)) ↪ α,
      event p (fun z => maps (v z) x y) ≤ (1+e)/(n.descFactorial ((2*i+1)+(2*i+1)) : ℝ)) :
    ∃ z, 0 < p z ∧ ∀ i ∈ I, ∃ y : Fin (2*i+1) ↪ α, IsPath h (v z*h*(v z)⁻¹) y := by
  have hcount (i : ℕ) (hi : i ∈ I) : (f : ℝ) * (n : ℝ)^i / 2 ≤ listCount h i := by
    have heq : listCount h i = f * 2 ^ i * ((n-f)/2).descFactorial i := by
      have hcard := card_left h hh i
      rw [hfix, hdeg] at hcard
      exact (Fintype.card_congr (Equiv.refl _)).trans hcard
    rw [heq]
    exact count_lower hn (hsize i hi)
  have hfpos : 0 < f := by
    by_contra! hh'
    rw [Nat.eq_zero_of_le_zero hh', Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hf
    exact (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).not_ge hf
  have hc (i : ℕ) (hi : i ∈ I) : 0 < listCount h i := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    exact lt_of_lt_of_le (by positivity) (hcount i hi)
  refine exists_paths h hh I p v
    (fun i => (1-e)/(n.descFactorial (2*i+1) : ℝ))
    (fun i => (1+e)/(n.descFactorial ((2*i+1)+(2*i+1)) : ℝ))
    hp ht hc (fun i hi => single_positive he' (hd i hi))
    (fun _ _ => by positivity) h1 h2 ?_
  calc
    _ ≤ ∑ _i ∈ I, (8*e + 8*e) := sum_le_sum fun i hi =>
      add_le_add (reciprocal_error he he' hf (hd i hi) (hc i hi) (hcount i hi))
        (ratio_error hn he he' (hd i hi))
    _ = 16 * I.card * e := by rw [sum_const, nsmul_eq_mul]; ring
    _ < 1 := hsmall

end Six.OrbitAccuracy
end
end

section
/- Six/OrbitOrder.lean -/
/-! The odd-path product of order greater than the cube, with explicit
uniform bounds. See paper.tex, lines 608–615, 1055, 1179, 3198 and 3222. -/

open Equiv Finset Real Six.OrbitLaw

namespace Six.OrbitOrder

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V]
    {p : V → ℝ} {g : V → Perm α}

/-- One draw simultaneously realises every path needed for the order bound. -/
theorem large_order (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hm : Marginals p g ⌈10 * log (Fintype.card α)⌉₊ ((Fintype.card α:ℝ)^(-0.005:ℝ)))
    (hn : 10^12 ≤ log (Fintype.card α)) (a : Perm α) (hh : a ^ 2 = 1)
    (hf : (Fintype.card α:ℝ)^(0.5054:ℝ) ≤ ((univ.filter fun x => a x = x).card:ℝ))
    (hf' : ((univ.filter fun x => a x = x).card:ℝ) ≤ (Fintype.card α:ℝ)^(0.808:ℝ)) :
    ∃ i, 0 < p i ∧ Fintype.card α ^ 3 < orderOf (a * (g i * a * (g i)⁻¹)) := by
  let n := Fintype.card α
  let s := ⌈10 * log n⌉₊
  let f := (univ.filter fun x => a x = x).card
  let e := (n:ℝ)^(-0.005:ℝ)
  obtain ⟨he,heu,he16,hf2,hs2,hsize,_,hn8,_⟩ := OrbitCutoff.cutoff n f hn hf hf'
  have heI : 16 * ((indices s).card:ℝ) * e < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_indices s)) (by norm_num)) he.le) he16
  have hi (i : ℕ) (hit : i ∈ indices s) : 2*i*(f+1+2*i) ≤ n := by
    have a := mem_indices hit
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) hsize
  have hd (i : ℕ) (hit : i ∈ indices s) :
      (((2*i+1)+(2*i+1) : ℕ) : ℝ)^2 ≤ e*n := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hs2
    have a := mem_indices hit
    exact_mod_cast (show 2*i+1+(2*i+1) ≤ 2*s by omega)
  obtain ⟨z,hz,paths⟩ := OrbitAccuracy.exists_paths_of_accuracy a hh (indices s) p g
    (n:=n) (f:=f) rfl rfl hp ht (by omega) he.le heu heI hf2 hi hd
    (fun i hit x y => (hm _ (by have := mem_indices hit; change _ ≤ 2*s; omega) x y).1)
    (fun i hit x y => (hm _ (by have := mem_indices hit; change _ ≤ 2*s; omega) x y).2)
  exact ⟨z,hz,order_of_paths hn8 (Nat.le_ceil _) hh paths⟩



/-- The same experiment supplies the conjugator for the power selection
argument with any prescribed cost on a permutation group. -/
theorem supply {G : Subgroup (Perm α)} {D : Perm α → ℝ} {R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hm : Marginals p g ⌈10 * log (Fintype.card α)⌉₊ ((Fintype.card α:ℝ)^(-0.005:ℝ)))
    (hs : ∀ i, 0 < p i → g i ∈ G ∧ D (g i) ≤ R)
    (hn : 10^12 ≤ log (Fintype.card α)) (a : Perm α) (hh : a ^ 2 = 1)
    (hf : (Fintype.card α:ℝ)^(0.5054:ℝ) ≤ ((univ.filter fun x => a x = x).card:ℝ))
    (hf' : ((univ.filter fun x => a x = x).card:ℝ) ≤ (Fintype.card α:ℝ)^(0.808:ℝ)) :
    ∃ v ∈ G, D v ≤ R ∧ 2 * Fintype.card α < orderOf (a * (v * a * v⁻¹)) := by
  obtain ⟨i,hi,ho⟩ := large_order hp ht hm hn a hh hf hf'
  refine ⟨g i, (hs i hi).1, (hs i hi).2, lt_of_le_of_lt ?_ ho⟩
  obtain ⟨_,_,_,_,_,_,_,hn8,_⟩ := OrbitCutoff.cutoff _ _ hn hf hf'
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end Six.OrbitOrder
end

section
/- Six/OrbitStart.lean -/
/-! Convert the tuple law of the existing alternating-group development
to a single experiment with all the needed marginal estimates.
See paper.tex, lines 608–615, 1179 and 3217–3224. -/

open Equiv Finset Real Vtlean.NonVN Babai Babai.Alt
open Six.OrbitCount Six.OrbitLaw

namespace Six.OrbitStart

variable {n k j : ℕ} {B : Finset (A n)} {δ : ℝ}

noncomputable def weights (μ : Babai.Law B) (z : ↥B) : ℝ := μ.weight z.val

theorem weights_total (μ : Babai.Law B) : ∑ z, weights μ z = 1 := by
  unfold weights
  rw [Finset.sum_coe_sort]
  exact μ.sum_weight

theorem weights_pos (μ : Babai.Law B) (z : ↥B) : 0 ≤ weights μ z := μ.weight_nonneg _

theorem mix_event (μ : Babai.Law B) (hn : k+2 ≤ n) (hμ : μ.Mixes (Tuples n k) δ)
    (hj : j ≤ k) (x y : Tuples n j) :
    (1-δ) / (n.descFactorial j : ℝ) ≤ event (weights μ) (fun z => maps z.val.val x y) ∧
    event (weights μ) (fun z => maps z.val.val x y) ≤ (1+δ) / (n.descFactorial j : ℝ) := by
  classical
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb (by omega)⟩
  have htr : MulAction.IsPretransitive (A n) (Tuples n j) :=
    transitive (n:=n) (k:=j) (by omega)
  let p := MulActionHom.embMap (A n) (Fin n) (Fin.castLEEmb hj)
  have hsmall := @Babai.Law.Mixes.quotient (A n) (Tuples n j) (Tuples n k)
    _ _ _ _ _ _ _ _ _ _ htr hμ p p.map_smul
  have bound := Babai.Law.mixes_iff.mp hsmall x y
  have he : event (weights μ) (fun z => maps z.val.val x y) =
      μ.mean (fun g => if g • x = y then 1 else 0) := by
    rw [μ.weighted, event, ← Finset.sum_coe_sort B]
    apply Finset.sum_congr rfl
    intro g hg
    have eqv : maps g.val.val x y ↔ g.val • x = y :=
      ⟨fun h => Function.Embedding.ext h, fun e t =>
        congrArg (fun u : Tuples n j => u t) e⟩
    simp only [eqv, mul_ite, mul_one, mul_zero, weights]
  rw [tuple_card] at bound
  rw [he, div_eq_mul_inv, div_eq_mul_inv]
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  rw [sub_mul, add_mul, one_mul]
  constructor <;> linarith! only [lo,hi]





theorem marginals (μ : Babai.Law B) (hn : k+2 ≤ n) (hμ : μ.Mixes (Tuples n k) δ)
    {s : ℕ} (hs : 2*s ≤ k) :
    Marginals (weights μ) (fun z => z.val.val) s δ := by
  intro j hj x y
  rw [Fintype.card_fin]
  exact mix_event μ hn hμ (hj.trans hs) x y

theorem fixed_eq (a : A n) : (univ.filter fun x => a.val x = x) = fixed a := by
  ext
  simp

variable {S : Finset (A n)} {r : ℝ}

/-- The intermediate law for the first walk suffices for the odd path branch
of the second walk. This also gives the order input to the fixed-set reductions. -/
theorem conjugator (hn : 10^12 ≤ log (n:ℝ)) (level : Level S r k)
    (hk : 2 * ⌈10 * log (n:ℝ)⌉₊ ≤ k) (a : A n) (hh : a^2 = 1)
    (hf : (n:ℝ)^(0.5054:ℝ) ≤ ((fixed a).card:ℝ))
    (hf' : ((fixed a).card:ℝ) ≤ (n:ℝ)^(0.808:ℝ)) :
    ∃ v ∈ ball S r, n ^ 3 < orderOf (a * (v*a*v⁻¹)) := by
  obtain ⟨hkn,μ,hμ⟩ := level
  obtain ⟨_,_,_,_,_,_,_,hn8,hδ⟩ := OrbitCutoff.cutoff n _ hn hf hf'
  have hs : 1 ≤ ⌈10 * log (n:ℝ)⌉₊ := by
    have aux : (1:ℝ) ≤ ⌈10 * log (n:ℝ)⌉₊ := by linarith [Nat.le_ceil (10*log (n:ℝ))]
    exact_mod_cast aux
  have hpre : precision n k ≤ (n:ℝ)^(-0.005:ℝ) := by
    have hn1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
    refine le_trans ?_ hδ
    rw [precision, one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hn1 (by omega))
  have hm := marginals μ hkn (hμ.weaken hpre) hk
  have hh' : a.val ^ 2 = 1 := by rw [← Subgroup.coe_pow, hh, Subgroup.coe_one]
  have ho := OrbitOrder.large_order (weights_pos μ) (weights_total μ) (g:=fun z => z.val.val)
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [Fintype.card_fin] using hn)
    a.val hh' (by simpa only [fixed_eq, Fintype.card_fin] using hf)
    (by simpa only [fixed_eq, Fintype.card_fin] using hf')
  obtain ⟨v,_,hv⟩ := ho
  refine ⟨v.val,v.property,?_⟩
  rw [← Subgroup.orderOf_coe]
  rw [Fintype.card_fin] at hv
  exact hv

end Six.OrbitStart
end

section
/- Six/OrbitOpening.lean -/
/-! The odd-path alternative in the second opening. The high-volume case
and the climb from pairs are separate. See paper.tex lines 1171–1179,
2475–2479, 3211–3226. -/

open Finset Real Vtlean.NonVN Babai Babai.Alt

namespace Six.OrbitOpening

variable {n : ℕ} {S : Finset (A n)}

theorem degree_needed (large : 10^12 ≤ log (n:ℝ)) :
    2 * ⌈10 * log (n:ℝ)⌉₊ ≤ ⌈(log (n:ℝ))^(1901/1000:ℝ)⌉₊ := by
  let L := log (n:ℝ)
  have lp : 1 ≤ L := by unfold L; linarith
  have lp' : 0 < L := by linarith
  have aux : 22 ≤ L^(901/1000:ℝ) := by
    refine le_trans (b:=L^((1:ℝ)/2)) ?_ (rpow_le_rpow_of_exponent_le lp (by norm_num))
    rw [← Real.sqrt_eq_rpow]
    exact le_sqrt_of_sq_le (by unfold L; linarith)
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  rw [show (1901/1000:ℝ) = 1 + 901/1000 by norm_num, Real.rpow_add lp', Real.rpow_one]
  push_cast
  have ce := Nat.ceil_lt_add_one (show 0 ≤ 10 * L by positivity)
  change 2 * (⌈10*L⌉₊:ℝ) ≤ L * L^(901/1000:ℝ)
  linarith only [ce, mul_le_mul_of_nonneg_left aux lp'.le, lp]

private theorem cost (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ)) :
    2 * (n:ℝ)^(1/1000:ℝ) + (2 * (n:ℝ)^(1/1000:ℝ) + 2 * (n:ℝ)^(104135/100000:ℝ))
      ≤ (n:ℝ)^(10414/10000:ℝ) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have small : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(104135/100000:ℝ) :=
    rpow_le_rpow_of_exponent_le one (by norm_num)
  have large' : 6 ≤ (n:ℝ)^(1/20000:ℝ) := by
    rw [Real.rpow_def_of_pos hp]
    exact le_trans (by linarith only [large]) (Real.add_one_le_exp _)
  rw [show (10414/10000:ℝ) = 104135/100000 + 1/20000 by norm_num, Real.rpow_add hp]
  linarith only [small, mul_le_mul_of_nonneg_left large'
    (show 0 ≤ (n:ℝ)^(104135/100000:ℝ) by positivity)]

/-- An involution in the exceptional branch directly produces the large order
word without using any trace assumption. -/
theorem odd_branch (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (level : Level S ((n:ℝ)^(104135/100000:ℝ)) ⌈(log (n:ℝ))^(1901/1000:ℝ)⌉₊)
    (a : A n) (ha : a ∈ ball S (2 * (n:ℝ)^(1/1000:ℝ))) (hh : a ^ 2 = 1)
    (hf : (n:ℝ)^(5054/10000:ℝ) ≤ ((fixed a).card:ℝ))
    (hf' : ((fixed a).card:ℝ) ≤ (n:ℝ)^(52/100:ℝ)) :
    ∃ u ∈ ball S ((n:ℝ)^(10414/10000:ℝ)), n^3 < orderOf u := by
  have hlo : (n:ℝ)^(0.5054:ℝ) ≤ ((fixed a).card:ℝ) := by
    rw [show (0.5054:ℝ) = 5054/10000 by norm_num]
    exact hf
  have hup : ((fixed a).card:ℝ) ≤ (n:ℝ)^(0.808:ℝ) :=
    hf'.trans (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))
  obtain ⟨v,hv,ho⟩ := OrbitStart.conjugator large level (degree_needed large) a hh hlo hup
  refine ⟨a*(v*a*v⁻¹), ball_mono (cost hn large) ?_, ho⟩
  exact mem_ball_mul (by positivity) (by positivity) ha
    (conjugate_length (by positivity) (by positivity) ha hv)




/-- The first pair transport and the second opening, with the exceptional
involution completely eliminated using the intermediate first law. -/
theorem opening_622 (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)))
    (sep₁ : ∀ g ∈ ball S ((n:ℝ)^(185/100:ℝ)), g ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(52/100:ℝ))
    (sep₂ : ∀ g ∈ ball S ((n:ℝ)^(1125/1000:ℝ)), g^2 ≠ 1 →
      ((fixed g).card : ℝ) ≤ (n:ℝ)^(5054/10000:ℝ)) :
    Reaches (ball S ((n:ℝ)^(104125/100000:ℝ))) (Tuples n 2) ∧
      (Level S ((n:ℝ)^(104135/100000:ℝ)) ⌈(log (n:ℝ))^(1901/1000:ℝ)⌉₊ →
        (∃ u ∈ ball S ((n:ℝ)^(1066/1000:ℝ)), n^3 < orderOf u) ∨
        Reaches (ball S ((n:ℝ)^(101205/100000:ℝ))) (Tuples n 2)) := by
  obtain ⟨first,second⟩ := OrbitTransport.both_openings_622 hn large gen rich sep₁ sep₂
  refine ⟨first,fun level => ?_⟩
  rcases second with ⟨a,ha,_,hh,hf,hf'⟩ | pairs
  · obtain ⟨u,hu,ho⟩ := odd_branch hn large level a ha hh hf.le hf'
    exact Or.inl ⟨u, ball_mono
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)) hu,ho⟩
  · exact Or.inr pairs

end Six.OrbitOpening
end
