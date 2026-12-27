import OpenCore

/-!
For the repeated grids use Y = dif X a b.  The line bound controls a
single fresh letter. Even when all other list indices are shared, replacing
this one letter leaves the second observation unchanged. The raw estimates
retain the true mean before using its upper bound. The centred estimates
are ready to sum over pairs of grid indices.
-/

noncomputable section
open Diameter250.Faster.Independent.Core
namespace Diameter250.Faster.Independent.GridPair

/-- Exchange a selected part of a uniform object with a fresh uniform coin.
The exchange must be involutive, so no conditional law is assumed. -/
private theorem fresh {U V : Type} [Finite U] [Nonempty U] [Finite V] [Nonempty V]
    (get : U → V) (put : U → V → U)
    (hget : ∀ z x, get (put z x) = x) (hput : ∀ z x, put (put z x) (get z) = z)
    (F : U → ℝ) :
    (unif U).ex F = (unif U).ex fun z => (unif V).ex fun x => F (put z x) := by
  let sw : U × V → U × V := fun p => (put p.1 p.2, get p.1)
  have hinv : Function.Involutive sw := by
    rintro ⟨z,x⟩
    exact Prod.ext (hput z x) (hget z x)
  let e : U × V ≃ U × V := ⟨sw, sw, hinv, hinv⟩
  have he := ex_unif_equiv e (fun p => F p.1)
  rw [ex_unif_pair, ex_unif_pair] at he
  simp only [Law.ex_const] at he
  exact he.symm

variable {P : Type} {n l : ℕ} [Fintype P] [NeZero n] [NeZero l]

/-- Insert a complete fresh tuple at the positions selected by i. -/
private def putTuple (i : Index P l) (z : Grid P n l) (x : Input P n) : Grid P n l :=
  fun c => Function.update (z c) (i c) (x c)

omit [Fintype P] [NeZero n] [NeZero l] in
private lemma pick_put (i : Index P l) (z : Grid P n l) (x : Input P n) :
    pick (putTuple i z x) i = x := by
  funext c
  exact Function.update_self _ _ _

private lemma resample (i : Index P l) (F : Grid P n l → ℝ) :
    (unif (Grid P n l)).ex F =
      (unif (Grid P n l)).ex fun z => (unif (Input P n)).ex fun x => F (putTuple i z x) := by
  refine fresh (fun z => pick z i) (putTuple i) (pick_put i) ?_ F
  intro z x
  funext c
  simp only [putTuple, pick, Function.update_idem, Function.update_eq_self]

theorem pick_mean (Y : Input P n → ℝ) (i : Index P l) :
    (unif (Grid P n l)).ex (fun z => Y (pick z i)) = (unif (Input P n)).ex Y := by
  rw [resample i]
  simp only [pick_put, Law.ex_const]

/-- When the list positions differ everywhere, the two observations are independent. -/
theorem pair_disjoint (Y : Input P n → ℝ) (i j : Index P l) (hij : ∀ c, i c ≠ j c) :
    (unif (Grid P n l)).ex (fun z => Y (pick z i) * Y (pick z j)) =
      ((unif (Input P n)).ex Y)^2 := by
  have hj (z : Grid P n l) (x : Input P n) : pick (putTuple i z x) j = pick z j := by
    funext c
    exact Function.update_of_ne (hij c).symm _ _
  rw [resample i]
  simp only [pick_put, hj, Law.ex_mul_const, Law.ex_const_mul, pick_mean, sq]

theorem centered_identity (Y : Input P n → ℝ) (i j : Index P l) :
    (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
      (Y (pick z j) - (unif (Input P n)).ex Y)) =
    (unif (Grid P n l)).ex (fun z => Y (pick z i) * Y (pick z j)) -
      ((unif (Input P n)).ex Y)^2 := by
  simp only [sub_mul, mul_sub, Law.ex_sub, Law.ex_const_mul, Law.ex_mul_const,
    Law.ex_const, pick_mean]
  ring

theorem center_disjoint (Y : Input P n → ℝ) (i j : Index P l)
    (hij : ∀ c, i c ≠ j c) :
    (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
      (Y (pick z j) - (unif (Input P n)).ex Y)) = 0 := by
  rw [centered_identity, pair_disjoint Y i j hij, sub_self]

variable [DecidableEq P]

/-- Replace just the entry at position k of the c-list. -/
private def putCell (c : P) (k : Fin l) (z : Grid P n l) (a : Fin n) : Grid P n l :=
  Function.update z c (Function.update (z c) k a)

omit [NeZero l] in
private lemma fresh_cell (c : P) (k : Fin l) (F : Grid P n l → ℝ) :
    (unif (Grid P n l)).ex F =
      (unif (Grid P n l)).ex fun z => (unif (Fin n)).ex fun a => F (putCell c k z a) := by
  refine fresh (fun z => z c k) (putCell c k) ?_ ?_ F
  · intro z a
    simp only [putCell, Function.update_self]
  · intro z a
    simp only [putCell, Function.update_self, Function.update_idem, Function.update_eq_self]

omit [Fintype P] in
private lemma line_mean (Y : Input P n → ℝ) {A : ℝ}
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A)
    (z : Input P n) (c : P) :
    (unif (Fin n)).ex (fun a => Y (Function.update z c a)) ≤ A / (n : ℝ) := by
  rw [ex_unif, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (hline z c) (Nat.cast_nonneg n)

/-- Only one of the two differing list entries needs to be resampled. -/
theorem pair_ne_sharp (Y : Input P n → ℝ) (i j : Index P l) {A : ℝ}
    (h0 : ∀ z, 0 ≤ Y z)
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A)
    (hij : i ≠ j) :
    (unif (Grid P n l)).ex (fun z => Y (pick z i) * Y (pick z j)) ≤
      A / (n : ℝ) * (unif (Input P n)).ex Y := by
  obtain ⟨c,hc⟩ := Function.ne_iff.mp hij
  have hi (z : Grid P n l) (a : Fin n) :
      pick (putCell c (i c) z a) i = Function.update (pick z i) c a := by
    funext d
    by_cases hd : d = c
    · subst d
      simp only [putCell, pick, Function.update_self]
    · simp only [putCell, pick, Function.update_of_ne hd]
  have hj (z : Grid P n l) (a : Fin n) :
      pick (putCell c (i c) z a) j = pick z j := by
    funext d
    by_cases hd : d = c
    · subst d
      simp only [putCell, pick, Function.update_self, Function.update_of_ne hc.symm]
    · simp only [putCell, pick, Function.update_of_ne hd]
  rw [fresh_cell c (i c), ← pick_mean Y j, ← Law.ex_const_mul]
  apply Law.ex_mono
  intro z
  simp only [hi, hj, Law.ex_mul_const]
  exact mul_le_mul_of_nonneg_right (line_mean Y hline _ c) (h0 _)

omit [DecidableEq P] in
theorem pair_diag_sharp (Y : Input P n → ℝ) (i j : Index P l) {D : ℝ}
    (h0 : ∀ z, 0 ≤ Y z) (hD : ∀ z, Y z ≤ D) (hij : i = j) :
    (unif (Grid P n l)).ex (fun z => Y (pick z i) * Y (pick z j)) ≤
      D * (unif (Input P n)).ex Y := by
  rw [hij, ← pick_mean Y j, ← Law.ex_const_mul]
  exact Law.ex_mono _ fun _ => mul_le_mul_of_nonneg_right (hD _) (h0 _)

variable [Nonempty P]

theorem mean_le (Y : Input P n → ℝ) {A : ℝ}
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A) :
    (unif (Input P n)).ex Y ≤ A / (n : ℝ) := by
  obtain ⟨c⟩ := ‹Nonempty P›
  rw [fresh (fun z : Input P n => z c) (fun z a => Function.update z c a)
    (fun z a => Function.update_self _ _ _)
    (fun z a => by simp only [Function.update_idem, Function.update_eq_self]) Y]
  exact Law.ex_le_const _ fun z => line_mean Y hline z c

theorem pair_ne (Y : Input P n → ℝ) (i j : Index P l) {A : ℝ}
    (h0 : ∀ z, 0 ≤ Y z)
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A)
    (hij : i ≠ j) :
    (unif (Grid P n l)).ex (fun z => Y (pick z i) * Y (pick z j)) ≤ (A / (n : ℝ))^2 := by
  have hm := mean_le Y hline
  rw [sq]
  exact (pair_ne_sharp Y i j h0 hline hij).trans
    (mul_le_mul_of_nonneg_left hm ((Law.ex_nonneg _ Y h0).trans hm))

theorem pair_diag (Y : Input P n → ℝ) (i j : Index P l) {A D : ℝ}
    (h0 : ∀ z, 0 ≤ Y z) (hD : ∀ z, Y z ≤ D)
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A)
    (hij : i = j) :
    (unif (Grid P n l)).ex (fun z => Y (pick z i) * Y (pick z j)) ≤ D * (A / (n : ℝ)) := by
  have hd : 0 ≤ D := (h0 (fun _ => 0)).trans (hD _)
  exact (pair_diag_sharp Y i j h0 hD hij).trans
    (mul_le_mul_of_nonneg_left (mean_le Y hline) hd)

theorem center_ne (Y : Input P n → ℝ) (i j : Index P l) {A : ℝ}
    (h0 : ∀ z, 0 ≤ Y z)
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A)
    (hij : i ≠ j) :
    (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
      (Y (pick z j) - (unif (Input P n)).ex Y)) ≤ (A / (n : ℝ))^2 := by
  rw [centered_identity]
  exact (sub_le_self _ (sq_nonneg _)).trans (pair_ne Y i j h0 hline hij)

theorem center_diag (Y : Input P n → ℝ) (i j : Index P l) {A D : ℝ}
    (h0 : ∀ z, 0 ≤ Y z) (hD : ∀ z, Y z ≤ D)
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A)
    (hij : i = j) :
    (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
      (Y (pick z j) - (unif (Input P n)).ex Y)) ≤ D * (A / (n : ℝ)) := by
  rw [centered_identity]
  exact (sub_le_self _ (sq_nonneg _)).trans (pair_diag Y i j h0 hD hline hij)


end Diameter250.Faster.Independent.GridPair
