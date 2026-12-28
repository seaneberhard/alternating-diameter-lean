import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic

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
