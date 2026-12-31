import Subset.Step06

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/ShortTest.lean -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.ShortTest
open Core

/-- Two fixed constants, chosen independently of the arity. -/
structure Settings where
  power : ℝ
  motion : ℝ
  pos : 0 < power
  moved : 0 < motion
  bound : motion ≤ 1

def specific : Settings where
  power := 9070/100000
  motion := 1/5
  pos := by norm_num
  moved := by norm_num
  bound := by norm_num


def Inputs (cfg : Settings) {n : ℕ} (b V : Law (A n)) : Prop :=
  (∀ g, b.mass g ≤ exp (-((n:ℝ)^cfg.power)/10)) ∧
  (∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
    cfg.motion * (n:ℝ) ≤ ((h⁻¹*g).val.support.card:ℝ)) ∧
  (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2)

def Strong (cfg : Settings) (P : Type) [Fintype P] [DecidableEq P] (C m : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
    Inputs cfg b V → lines X C → m ≤ mass X - centre X → centre X ≤ m/4 →
    b.ex (err X) + V.ex (err X) ≤ ε → False

def Above (cfg : Settings) (k : ℕ) : Prop :=
  ∀ {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {D t : ℝ},
    k ≤ Fintype.card Q → 1 ≤ D → 0 < t → t ≤ 1 → Strong cfg Q D t

end Diameter250.Faster.Independent.ShortTest
end

/- Sharper/ClipCost.lean -/
/-!
The small excess case in the array argument of Section 5. Take τ = n^(β-1)
and use cap X τ when weight (ker X τ) is small. Clipping commutes with the
simultaneous relabelling of every coordinate, so it costs nothing in err.
The exact decomposition mass_eq also controls the lower bound for mass.
-/

noncomputable section
open Finset Real
namespace Diameter250.Faster.Independent.ClipCost
open Diameter250.Faster.Independent.Core

variable {n : ℕ} {P : Type} [Fintype P] [NeZero n] {X : Arr P n} {A τ : ℝ}

private theorem scalar (ht : 0 < τ) (x : ℝ) :
    let y := max (-√τ) (min (√τ) x)
    let e := max 0 (x^2 - τ)
    y^2 ≤ τ ∧ x^2 = y^2 + e ∧ (x-y)^2 ≤ e := by
  dsimp only
  have hp := Real.sqrt_nonneg τ
  have hs := Real.sq_sqrt ht.le
  have hpm : -√τ ≤ √τ := neg_le_self hp
  rcases le_total x (-√τ) with hl | hl
  · have he : (x - -√τ)^2 ≤ x^2 - τ := by
      linarith only [hs, mul_nonneg hp (sub_nonneg.mpr hl)]
    rw [min_eq_right (hl.trans hpm), max_eq_left hl,
      max_eq_right ((sq_nonneg _).trans he)]
    exact ⟨by rw [neg_sq, hs], by rw [neg_sq, hs]; ring, he⟩
  rcases le_total (√τ) x with hu | hu
  · have he : (x - √τ)^2 ≤ x^2 - τ := by
      linarith only [hs, mul_nonneg hp (sub_nonneg.mpr hu)]
    rw [min_eq_left hu, max_eq_right hpm, max_eq_right ((sq_nonneg _).trans he)]
    exact ⟨hs.le, by rw [hs]; ring, he⟩
  have hx : x^2 ≤ τ := by
    linarith only [hs, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  rw [min_eq_right hu, max_eq_right hl, max_eq_left (sub_nonpos.mpr hx)]
  exact ⟨hx, by ring, by simp⟩

theorem cap_sq (X : Arr P n) (ht : 0 < τ) (z : Input P n) (i : Fin n) :
    (cap X τ z i)^2 ≤ τ := (scalar ht (X z i)).1

theorem sq_eq (X : Arr P n) (ht : 0 < τ) (z : Input P n) (i : Fin n) :
    (X z i)^2 = (cap X τ z i)^2 + ker X τ z i := (scalar ht (X z i)).2.1

theorem cap_lines [DecidableEq P] (h : lines X A) (ht : 0 < τ) :
    lines (cap X τ) A := by
  have hle (z : Input P n) (i : Fin n) : (cap X τ z i)^2 ≤ (X z i)^2 :=
    (le_add_of_nonneg_right (show 0 ≤ ker X τ z i from le_max_left _ _)).trans_eq
      (sq_eq X ht z i).symm
  constructor
  · intro z
    exact (sum_le_sum (fun i _ => hle z i)).trans (h.1 z)
  intro z c i
  exact (sum_le_sum (fun a _ => hle (Function.update z c a) i)).trans (h.2 z c i)

theorem cap_dist (X : Arr P n) (ht : 0 < τ) :
    Core.dist X (cap X τ) ≤ weight (ker X τ) := by
  unfold Core.dist weight
  exact Law.ex_mono _ fun z => sum_le_sum fun i _ => (scalar ht (X z i)).2.2

private theorem clip_lipschitz (a x y : ℝ) :
    (max (-a) (min a x) - max (-a) (min a y))^2 ≤ (x-y)^2 := by
  apply sq_le_sq.mpr
  have zero : |a-a| ≤ |x-y| := by rw [sub_self, abs_zero]; exact abs_nonneg _
  have zero' : |-a - -a| ≤ |x-y| := by rw [sub_self, abs_zero]; exact abs_nonneg _
  exact (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le zero' ((abs_min_sub_min_le_max _ _ _ _).trans (max_le zero le_rfl)))

/-- In particular, the same pointwise bound holds before averaging over
either of the two word laws. -/
theorem cap_err (X : Arr P n) (τ : ℝ) (g : Babai.Alt.A n) :
    err (cap X τ) g ≤ err X g := by
  unfold err Core.dist
  refine Law.ex_mono _ fun z => sum_le_sum fun i _ => ?_
  exact clip_lipschitz (√τ) (X z i) (shift X g z i)

theorem mass_eq (X : Arr P n) (ht : 0 < τ) :
    mass X = mass (cap X τ) + weight (ker X τ) := by
  unfold mass weight
  rw [← Law.ex_add]
  refine Law.ex_congr _ fun z => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => sq_eq X ht z i

theorem cap_mass (X : Arr P n) (ht : 0 < τ) :
    mass X ≤ 2 * mass (cap X τ) + 2 * weight (ker X τ) := by
  have nn : 0 ≤ mass X := Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [nn, mass_eq X ht]

/-- The projection onto the constant output direction is contractive in
counting norm. This estimate works for any perturbation of the array. -/
theorem centre_change (X Y : Arr P n) :
    centre Y ≤ 2 * centre X + 2 * Core.dist X Y := by
  unfold centre Core.dist
  rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun z => ?_
  have h := Babai.sum_sq_le (fun i => X z i - Y z i)
  rw [Fintype.card_fin, Babai.energy, sum_sub_distrib] at h
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  apply (div_le_iff₀ hn).mpr
  rw [add_mul, mul_assoc 2 (_ / _) _, div_mul_cancel₀ _ hn.ne']
  linarith only [h, sq_nonneg (2*(∑ i, X z i) - (∑ i, Y z i))]

theorem cap_centre (X : Arr P n) (ht : 0 < τ) :
    centre (cap X τ) ≤ 2 * centre X + 2 * weight (ker X τ) := by
  apply (centre_change X _).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cap_dist X ht) (by norm_num))


end Diameter250.Faster.Independent.ClipCost
end

/- Sharper/ShortBridge.lean -/
/-!
Take j so large that a grid of exponent a has aj > 1. With j inputs
even an unclipped array is detected. For fewer inputs, either clipping
at the reciprocal scale 1/j leaves enough mass, or the common-output
construction produces an obstruction at a larger arity.
-/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.ShortBridge
variable {cfg : ShortTest.Settings}
open ShortTest Core

def GridBound (cfg : ShortTest.Settings) (j : ℕ) : Prop :=
  ∀ {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C m : ℝ},
    2 ≤ Fintype.card P → 1 ≤ C → 0 < m → m ≤ 1 → ∀ B : ℝ, 0 < B →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
      Inputs cfg b V → lines X C → m ≤ mass X - centre X →
      ((∀ z i, X z i ^ 2 ≤ B*(n:ℝ)^(1/(j:ℝ)-1)) ∨ j ≤ Fintype.card P) →
      b.ex (err X) + V.ex (err X) ≤ ε → False

def TailBound (cfg : ShortTest.Settings) : Prop :=
  ∀ {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C : ℝ},
    2 ≤ Fintype.card P → Above cfg (2 * Fintype.card P - 1) →
    1 ≤ C → ∀ M : ℝ, 0 < M → ∀ j : ℕ, 1 ≤ j →
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n},
      Inputs cfg b V → lines X C → b.ex (err X) + V.ex (err X) ≤ ε →
      weight (ker X (B*(n:ℝ)^(1/(j:ℝ)-1))) ≤ M

variable {j : ℕ}

theorem wide (hj : 2 ≤ j) (test : GridBound cfg j) : Above cfg j := by
  intro P _ _ _ C m hq hc hm hm1
  obtain ⟨ε,he,grid⟩ := test (P:=P) (by omega) hc hm hm1 1 zero_lt_one
  refine ⟨ε,he,?_⟩
  filter_upwards [grid] with n here
  intro _ b V X input line low _ cost
  exact here input line low (Or.inr hq) cost

theorem lower (hj : 2 ≤ j) (test : GridBound cfg j) (tail : TailBound cfg) {k : ℕ} (hk : 2 ≤ k)
    (next : Above cfg (2*k-1)) : Above cfg k := by
  intro P _ _ _ C m hq hc hm hm1
  have deep : Above cfg (2*Fintype.card P-1) := by
    intro Q _ _ _ D t size
    exact next (Q:=Q) (by omega)
  obtain ⟨B,η,hB,hη,high⟩ := tail (hk.trans hq) deep hc (m/16) (by positivity) j (by omega)
  obtain ⟨ε,he,grid⟩ := test (hk.trans hq) hc (half_pos hm)
    ((half_lt_self hm).le.trans hm1) B hB
  refine ⟨_,lt_min hη he,?_⟩
  filter_upwards [high,grid] with n top here
  intro _ b V X input line low cen cost
  let τ := B*(n:ℝ)^(1/(j:ℝ)-1)
  have ht : 0 < τ := mul_pos hB (rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _)
  have loss : weight (ker X τ) ≤ m/16 := by
    have loss := top input line (cost.trans (min_le_left _ _))
    exact loss
  have alive : m/2 ≤ mass (cap X τ) - centre (cap X τ) := by
    linarith only [hm,loss,low,cen,ClipCost.mass_eq X ht,ClipCost.cap_centre X ht]
  refine here input (ClipCost.cap_lines line ht) alive (Or.inl (ClipCost.cap_sq X ht)) ?_
  exact (add_le_add (b.ex_mono (ClipCost.cap_err X τ))
    (V.ex_mono (ClipCost.cap_err X τ))).trans (cost.trans (min_le_right _ _))

theorem all (hj : 2 ≤ j) (test : GridBound cfg j) (tail : TailBound cfg) :
    Above cfg 2 := by
  have down : ∀ l k : ℕ, j ≤ l + k → 2 ≤ k → Above cfg k := by
    intro l
    induction l with
    | zero =>
      intro k h hk Q _ _ _ D t size
      exact wide hj test (Q:=Q) (by omega)
    | succ l ih =>
      intro k h hk
      exact lower hj test tail hk (ih (2*k-1) (by omega) (by omega))
  intro Q _ _ _ D t size
  exact down j 2 (by omega) le_rfl (Q:=Q) size

end Diameter250.Faster.Independent.ShortBridge
end

/- Sharper/GridPair.lean -/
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
end

/- Sharper/GridSecond.lean -/
/-!
## A second moment bound for a Cartesian grid

For the repeated-grid test take Y = dif X i j (without the extra factor n).
The line sums and maximum are then at most 4 times the line energy bound
and 4 times the maximum squared entry, respectively. Scale the resulting
second moment by n² for the test in the proof of the quarter proposition.

We average the covariance over ordered index pairs. Every coincident
coordinate can pay the off-diagonal bound. The full diagonal is paid at
its exact probability, independently of that upper bound.
-/
noncomputable section

open Finset
open Diameter250.Faster.Independent.Core
namespace Diameter250.Faster.Independent.GridSecond

variable {P : Type} [Fintype P] {l n : ℕ} [NeZero l] [NeZero n]

theorem second_expansion {Ω I : Type*} (μ : Law Ω) (ν : Law I)
    (V : Ω → I → ℝ) (m : ℝ) :
    μ.ex (fun z => (ν.ex (V z) - m)^2) =
      ν.ex (fun i => ν.ex (fun j => μ.ex (fun z => (V z i - m) * (V z j - m)))) := by
  have h (z : Ω) : (ν.ex (V z) - m)^2 =
      ν.ex (fun i => ν.ex (fun j => (V z i - m) * (V z j - m))) := by
    simp only [Law.ex_const_mul, Law.ex_mul_const, Law.ex_sub, Law.ex_const, sq]
  rw [μ.ex_congr h, μ.ex_comm ν]
  exact ν.ex_congr fun i => μ.ex_comm ν (fun z j => (V z i - m) * (V z j - m))

theorem one_coordinate (c : P) (a : Fin l) (B : ℝ) :
    (unif (Index P l)).ex (fun j => if j c = a then B else 0) = B / (l : ℝ) := by
  have h : (unif (Index P l)).map (fun j => j c) = unif (Fin l) := by
    rw [unif_pi (fun _ : P => Fin l), Law.pi_map_apply]
  rw [← Law.ex_map (unif (Index P l)) (fun j => j c)
    (fun b => if b = a then B else 0), h, ex_unif]
  simp

variable [DecidableEq P]

theorem full_diagonal (i : Index P l) (C : ℝ) :
    (unif (Index P l)).ex (fun j => if j = i then C else 0) =
      C / (l : ℝ)^Fintype.card P := by
  rw [ex_unif]
  simp [Index]

/-- Count the contributions for one fixed first index. -/
theorem count_pairs (i : Index P l) (F : Index P l → ℝ) {B C : ℝ} (hB : 0 ≤ B)
    (hd : ∀ j, (∀ c, i c ≠ j c) → F j = 0)
    (hn : ∀ j, i ≠ j → F j ≤ B)
    (he : F i ≤ C) :
    (unif (Index P l)).ex F ≤
      (Fintype.card P : ℝ) * B / l + C / (l : ℝ)^Fintype.card P := by
  let w (c : P) (j : Index P l) : ℝ := if j c = i c then B else 0
  have hw (c : P) (j : Index P l) : 0 ≤ w c j := by
    unfold w
    split
    · exact hB
    · exact le_rfl
  have hsum (j : Index P l) : 0 ≤ ∑ c, w c j :=
    sum_nonneg fun c _ => hw c j
  have hu (j : Index P l) : F j ≤ (∑ c, w c j) + if j = i then C else 0 := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact he.trans (le_add_of_nonneg_left (hsum i))
    rw [ite_eq_right h, add_zero]
    by_cases d : ∀ c, i c ≠ j c
    · exact (hd j d).le.trans (hsum j)
    push Not at d
    obtain ⟨c,hc⟩ := d
    have t : w c j ≤ ∑ a, w a j := single_le_sum (fun a _ => hw a j) (mem_univ c)
    rw [show w c j = B from ite_eq_left hc.symm] at t
    exact (hn j (Ne.symm h)).trans t
  refine ((unif (Index P l)).ex_mono hu).trans_eq ?_
  rw [Law.ex_add, Law.ex_sum _ univ w, full_diagonal]
  simp only [w, one_coordinate, sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]

/-- Assembly from individual covariance estimates. -/
theorem grid_second_of_pairs (Y : Input P n → ℝ) {B C : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i j : Index P l, (∀ c, i c ≠ j c) →
      (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
        (Y (pick z j) - (unif (Input P n)).ex Y)) = 0)
    (hn : ∀ i j : Index P l, i ≠ j →
      (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
        (Y (pick z j) - (unif (Input P n)).ex Y)) ≤ B)
    (he : ∀ i : Index P l,
      (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
        (Y (pick z i) - (unif (Input P n)).ex Y)) ≤ C) :
    (unif (Grid P n l)).ex (fun z => (avg Y z - (unif (Input P n)).ex Y)^2) ≤
      (Fintype.card P : ℝ) * B / l + C / (l : ℝ)^Fintype.card P := by
  unfold avg
  rw [second_expansion (unif (Grid P n l)) (unif (Index P l))
    (fun z i => Y (pick z i)) ((unif (Input P n)).ex Y)]
  apply Law.ex_le_const
  intro i
  exact count_pairs i _ hB (hd i) (hn i) (he i)

variable [Nonempty P]

/-- One independent grid. The line bound A is a sum over n letters. -/
theorem grid_second (Y : Input P n → ℝ) {A D : ℝ}
    (h0 : ∀ z, 0 ≤ Y z) (hD : ∀ z, Y z ≤ D)
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A) :
    (unif (Grid P n l)).ex (fun z => (avg Y z - (unif (Input P n)).ex Y)^2) ≤
      (Fintype.card P : ℝ) * (A / n)^2 / l + D * (A / n) / (l : ℝ)^Fintype.card P :=
  grid_second_of_pairs (l := l) (C := D * (A / n)) Y (sq_nonneg (A / (n : ℝ)))
    (GridPair.center_disjoint Y)
    (fun i j => GridPair.center_ne Y i j h0 hline)
    (fun i => GridPair.center_diag Y i i h0 hD hline rfl)

/-- A refinement retaining the true mean. For a family of rare tests the
sum of these error bounds depends on their total mass. -/
theorem grid_second_mean (Y : Input P n → ℝ) {A D : ℝ}
    (h0 : ∀ z, 0 ≤ Y z) (hD : ∀ z, Y z ≤ D)
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A) :
    let m := (unif (Input P n)).ex Y
    (unif (Grid P n l)).ex (fun z => (avg Y z - m)^2) ≤
      (Fintype.card P : ℝ) * (A / n * m - m^2) / l + (D * m - m^2) / (l : ℝ)^Fintype.card P := by
  intro m
  have hB : 0 ≤ A / n * m - m^2 := by
    rw [sq]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (GridPair.mean_le Y hline)
      ((unif (Input P n)).ex_nonneg Y h0))
  refine grid_second_of_pairs (l := l) (C := D * m - m^2) Y hB
    (GridPair.center_disjoint Y) ?_ ?_
  · intro i j hij
    rw [GridPair.centered_identity]
    exact sub_le_sub (GridPair.pair_ne_sharp Y i j h0 hline hij) le_rfl
  · intro i
    rw [GridPair.centered_identity]
    exact sub_le_sub (GridPair.pair_diag_sharp Y i i h0 hD rfl) le_rfl

end Diameter250.Faster.Independent.GridSecond
end

/- Sharper/GridConfidence.lean -/
/-!
# Simultaneous confidence for repeated grids in Section 5

Use the one-grid variance bound and Chebyshev to supply `single`.
Independence is used between the K complete grids for a fixed pair.
The union bound is over pairs, so the permutation tested on the good
event may itself be chosen after observing the grids.
-/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.GridConfidence
open Diameter250.Faster.Independent.Core

/-- If a nonnegative average violates the doubled lower estimate,
the ordinary estimate fails on at least half the sample mass. -/
theorem half_bad {Ω : Type*} (ν : Law Ω) {Y : Ω → ℝ} {r u : ℝ}
    (hY : ∀ ω, 0 ≤ Y ω) (h : r > 2 * ν.ex Y + u) :
    (1:ℝ)/2 ≤ ν.pr (fun ω => r > Y ω + u) := by
  have pos : 0 < r-u := by linarith only [h,ν.ex_nonneg Y hY]
  have lower : r-u ≤ ν.ex (fun ω => Y ω + (if r > Y ω + u then r-u else 0)) := by
    apply ν.const_le_ex
    intro ω
    split
    · exact le_add_of_nonneg_left (hY ω)
    · linarith
  rw [ν.ex_add,ν.ex_ite (fun ω => r > Y ω + u) (r-u) 0,mul_zero,add_zero] at lower
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [lower,h]

/-- A product moment bound for the probability of at least K/2 failures.
The integer inequality K ≤ 2m avoids rounding when K is odd. -/
theorem half_tail {Ω : Type*} [Finite Ω] [Nonempty Ω] {K : ℕ} [NeZero K]
    (E : Ω → Prop) {c : ℝ} (hc : 1 ≤ c) :
    (unif (Fin K → Ω)).pr
      (fun z => (1:ℝ)/2 ≤ (unif (Fin K)).pr (fun k => E (z k))) ≤
      (((unif Ω).pr E * c^2 + (1-(unif Ω).pr E))/c)^K := by
  classical
  let φ (ω : Ω) : ℝ := if E ω then c^2 else 1
  let Z (z : Fin K → Ω) : ℝ := ∏ k, φ (z k)
  have cp : 0 < c := zero_lt_one.trans_le hc
  have nn (z : Fin K → Ω) : 0 ≤ Z z :=
    prod_nonneg fun _ _ => by unfold φ; split <;> positivity
  have large (z : Fin K → Ω)
      (h : (1:ℝ)/2 ≤ (unif (Fin K)).pr (fun k => E (z k))) : c^K ≤ Z z := by
    rw [pr_unif,Fintype.card_fin] at h
    have kp : 0 < (K:ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
    have count : K ≤ 2 * (univ.filter (fun k => E (z k))).card := by
      exact_mod_cast (show (K:ℝ) ≤ 2 * ((univ.filter (fun k => E (z k))).card:ℝ) by
        linarith only [(le_div_iff₀ kp).mp h])
    unfold Z φ
    rw [← prod_filter,prod_const,← pow_mul]
    exact pow_le_pow_right₀ hc count
  have moment : (unif (Fin K → Ω)).ex Z =
      ((unif Ω).pr E * c^2 + (1-(unif Ω).pr E))^K := by
    unfold Z
    rw [ex_unif_prod (Ω:=fun _ : Fin K => Ω) (fun _ => φ),prod_const,card_univ,
      Fintype.card_fin]
    unfold φ
    rw [Law.ex_ite,mul_one]
  apply ((unif (Fin K → Ω)).pr_mono large).trans
  apply ((unif (Fin K → Ω)).pr_ge_le nn (pow_pos cp K)).trans
  rw [moment,div_pow]

/-- Choose c = 4. Each failure contributes 16, and the product
expectation is bounded by (31/16)^K. -/
theorem repeated {Ω : Type*} [Finite Ω] [Nonempty Ω] {K : ℕ} [NeZero K]
    {Y : Ω → ℝ} {r u : ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    (single : (unif Ω).pr (fun ω => r > Y ω + u) ≤ 1/16) :
    (unif (Fin K → Ω)).pr
      (fun z => r > 2 * (unif (Fin K)).ex (fun k => Y (z k)) + u) ≤ (31/64:ℝ)^K := by
  let E (ω : Ω) := r > Y ω + u
  apply le_trans _ ((half_tail (K:=K) E (by norm_num : (1:ℝ) ≤ 4)).trans
    (pow_le_pow_left₀ ?_ ?_ K))
  · exact Law.pr_mono _ fun z h =>
      half_bad (unif (Fin K)) (Y:=fun k => Y (z k)) (fun k => hY _) h
  · linarith only [(unif Ω).pr_nonneg E]
  · change (unif Ω).pr E ≤ 1/16 at single
    linarith only [single]

variable {P : Type} [Fintype P] {n l K : ℕ} [NeZero n] [NeZero l] [NeZero K]
  {X : Arr P n} {η : ℝ}

theorem confidence_sharp
    (single : ∀ a b : Fin n, (unif (Grid P n l)).pr
      (fun z => edge X a b > avg (dif X a b) z + η/(n:ℝ)) ≤ 1/16) :
    (unif (Fin K → Grid P n l)).pr (fun z => ¬good X η z) ≤ (n:ℝ)^2 * (31/64:ℝ)^K := by
  let fail (p : Fin n × Fin n) (z : Fin K → Grid P n l) :=
    edge X p.1 p.2 > 2 * many (dif X p.1 p.2) z + η/(n:ℝ)
  have each (p : Fin n × Fin n) :
      (unif (Fin K → Grid P n l)).pr (fail p) ≤ (31/64:ℝ)^K := by
    have nn (z : Grid P n l) : 0 ≤ avg (dif X p.1 p.2) z :=
      Law.ex_nonneg _ _ fun _ => sq_nonneg _
    exact repeated (K:=K) nn (single p.1 p.2)
  have cover (z : Fin K → Grid P n l) (h : ¬good X η z) : ∃ p, fail p z := by
    unfold good at h
    push Not at h
    obtain ⟨a,b,e⟩ := h
    exact ⟨(a,b),e⟩
  apply ((unif (Fin K → Grid P n l)).pr_mono cover).trans
  apply ((unif (Fin K → Grid P n l)).pr_exists_le_card_mul_const (E:=fail) each).trans
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq]

/-- The n² 2⁻ᴷ estimate used with η equal to half the score threshold. -/
theorem confidence (_hη : 0 < η)
    (single : ∀ a b : Fin n, (unif (Grid P n l)).pr
      (fun z => edge X a b > avg (dif X a b) z + η/(n:ℝ)) ≤ 1/16) :
    (unif (Fin K → Grid P n l)).pr (fun z => ¬good X η z) ≤ (n:ℝ)^2 * (1/2:ℝ)^K :=
  (confidence_sharp (K:=K) single).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) K) (sq_nonneg _))

end Diameter250.Faster.Independent.GridConfidence
end

/- Sharper/GridTail.lean -/
/-!
# The lower tail for the repeated-grid test

Apply the second moment bound to the squared difference of two output
coordinates, without scaling the entries by n. A deficit of η/n then has
probability at most 1/16. The confidence estimate promotes this to a single
event for all output pairs, so the permutation may be chosen afterwards.
Use A for the bound on each line sum of squares and D for max X².
-/

noncomputable section
open Finset
namespace Diameter250.Faster.Independent.GridTail
open Core

/-- A lower tail measured about any specified centre m. -/
theorem lower_tail {Ω : Type*} (μ : Law Ω) (Y : Ω → ℝ) (m : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hv : μ.ex (fun z => (Y z - m)^2) ≤ δ^2 / 16) :
    μ.pr (fun z => m > Y z + δ) ≤ 1/16 := by
  have hd : 0 < δ^2 := sq_pos_of_pos hδ
  refine (μ.pr_mono ?_).trans ((μ.pr_ge_le (φ := fun z => (Y z - m)^2)
    (fun _ => sq_nonneg _) hd).trans ?_)
  · intro z hz
    rw [sub_sq_comm]
    exact pow_le_pow_left₀ hδ.le (by linarith only [hz]) 2
  · rw [div_le_iff₀ hd]
    linarith only [hv]

private theorem scaled {q l n A D η : ℝ} {p : ℕ} (hn : 0 < n)
    (h : q * (4*A)^2 / l + 16*D*A*n / l^p ≤ η^2 / 16) :
    q * (4*A / n)^2 / l + (4*D)*(4*A/n) / l^p ≤ (η/n)^2 / 16 := by
  have hh : 4*D*(4*A/n) = 16*D*A*n / n^2 := by field_simp; ring
  rw [hh, div_pow, div_pow]
  calc
    _ = (q * (4*A)^2 / l + 16*D*A*n / l^p) / n^2 := by ring
    _ ≤ (η^2/16) / n^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

private theorem diff_bound (a b : ℝ) : (a - b)^2 ≤ 2 * a^2 + 2 * b^2 := by
  nlinarith only [sq_nonneg (a+b)]

variable {P : Type} [Fintype P] [DecidableEq P] {n l K : ℕ} [NeZero n] [NeZero l]
    [NeZero K] {X : Arr P n} {A D η : ℝ}

omit [Fintype P] [DecidableEq P] [NeZero n] in
theorem diff_entry (hD : ∀ z i, X z i ^ 2 ≤ D) (a b : Fin n) (z : Input P n) :
    dif X a b z ≤ 4*D := by
  exact (diff_bound _ _).trans (by linarith only [hD z a, hD z b])

omit [Fintype P] [NeZero n] in
theorem diff_line (hline : lines X A) (a b : Fin n) (z : Input P n) (c : P) :
    ∑ i, dif X a b (Function.update z c i) ≤ 4*A := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    diff_bound (X (Function.update z c i) a) (X (Function.update z c i) b))).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [hline.2 z c a, hline.2 z c b]

omit [DecidableEq P] in
theorem single_grid_tail (a b : Fin n) (hη : 0 < η)
    (size : (Fintype.card P : ℝ)*(4*A)^2 / (l:ℝ) +
      16*D*A*(n:ℝ)/(l:ℝ)^Fintype.card P ≤ η^2 / 16)
    (second : (unif (Grid P n l)).ex (fun z => (avg (dif X a b) z -
        (unif (Input P n)).ex (dif X a b))^2) ≤
      (Fintype.card P : ℝ)*(4*A / (n:ℝ))^2 / (l:ℝ) +
        (4*D)*(4*A / (n:ℝ)) / (l:ℝ)^Fintype.card P) :
    (unif (Grid P n l)).pr (fun z => edge X a b > avg (dif X a b) z + η/(n:ℝ)) ≤
      1/16 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact lower_tail (unif (Grid P n l)) (avg (dif X a b)) (edge X a b)
    (div_pos hη hn) (second.trans (scaled hn size))


/-- A version for any proof of the single-grid second moment estimate. -/
theorem grid_tail_of_second
    (second : ∀ (Y : Input P n → ℝ) (B M : ℝ), (∀ z, 0 ≤ Y z) → (∀ z, Y z ≤ M) →
      (∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ B) →
      (unif (Grid P n l)).ex (fun z => (avg Y z - (unif (Input P n)).ex Y)^2) ≤
        (Fintype.card P : ℝ) * (B / (n:ℝ))^2 / (l:ℝ) +
          M * (B / (n:ℝ)) / (l:ℝ)^Fintype.card P)
    (hline : lines X A) (hD : ∀ z i, X z i ^ 2 ≤ D) (hη : 0 < η)
    (size : (Fintype.card P : ℝ)*(4*A)^2 / (l:ℝ) +
      16*D*A*(n:ℝ)/(l:ℝ)^Fintype.card P ≤ η^2 / 16) :
    (unif (Fin K → Grid P n l)).pr (fun z => ¬good X η z) ≤ (n:ℝ)^2 * (1/2:ℝ)^K := by
  refine GridConfidence.confidence (K := K) (l := l) (X := X) hη ?_
  intro a b
  apply single_grid_tail a b hη size
  exact second (dif X a b) (4*A) (4*D) (fun _ => sq_nonneg _)
    (diff_entry hD a b) (diff_line hline a b)


variable [Nonempty P]

/-- Uniform detection for all output pairs. Both sizes are finite, with no
limits hidden in the choice of the error or the number of repetitions. -/
theorem grid_tail (hline : lines X A) (hD : ∀ z i, X z i ^ 2 ≤ D)
    (_hA0 : 0 ≤ A) (_hD0 : 0 ≤ D) (hη : 0 < η)
    (size : (Fintype.card P : ℝ)*(4*A)^2 / (l:ℝ) +
      16*D*A*(n:ℝ)/(l:ℝ)^Fintype.card P ≤ η^2 / 16)
    (conf : (n:ℝ)^2 * (1/2:ℝ)^K ≤ 1/4) :
    (unif (Fin K → Grid P n l)).pr (fun z => ¬good X η z) ≤ 1/4 := by
  refine (grid_tail_of_second (l := l) (K := K) ?_ hline hD hη size).trans conf
  exact fun Y _ _ h0 h1 h2 => GridSecond.grid_second (l := l) Y h0 h1 h2

end Diameter250.Faster.Independent.GridTail
end

/- Sharper/PairScore.lean -/
/-!
For the fixed-degree argument apply `lower` to the array obtained after
trimming and to h = b'⁻¹ b on a nontrivial restriction fibre.  The array
uses the uniform distribution of input tuples and counting measure on the
output.  The conversion to the counting measure in `Covariance` is exact.
In particular the bound is uniform over h, including h chosen from the grid.
-/

noncomputable section
open Finset Babai.Alt Equiv Classical
namespace Diameter250.Faster.Independent.PairScore
open Diameter250.Faster.Independent.Core
variable {n : ℕ} {P : Type} [Fintype P] [NeZero n] {B : Finset (A n)} {μ : Babai.Law B}

private def raw (X : Arr P n) : Fin n → Input P n → ℝ := fun i z => X z i

private def relabel (g : A n) : Perm (Input P n) :=
  Equiv.arrowCongr (Equiv.refl P) g.val

private lemma raw_mass (X : Arr P n) :
    Covariance.mass (raw X) = (Fintype.card (Input P n) : ℝ) * mass X := by
  unfold Covariance.mass raw mass
  rw [← sum_eq_card_mul_ex_unif, sum_comm]

private lemma raw_centre (X : Arr P n) :
    Covariance.constantMass (raw X) = (Fintype.card (Input P n) : ℝ) * centre X := by
  unfold Covariance.constantMass raw centre
  rw [← sum_eq_card_mul_ex_unif, Finset.sum_div]

private lemma raw_err (μ : Babai.Law B) (X : Arr P n) :
    μ.mean (fun g => Covariance.error (raw X)
      (Covariance.relabel (raw X) g.val (relabel g))) =
      (Fintype.card (Input P n) : ℝ) * μ.mean (err X) := by
  rw [← μ.scale]
  apply μ.congr
  intro g _
  rw [Covariance.error, err, Core.dist, ← sum_eq_card_mul_ex_unif, sum_comm]
  rfl

private lemma raw_score (X : Arr P n) (h : Perm (Fin n)) :
    (Fintype.card (Input P n) : ℝ) * score X h =
      2 * (Covariance.mass (raw X) - Covariance.test (raw X) h) := by
  rw [← Covariance.edge_test]
  calc
    _ = ∑ i, Covariance.edge (raw X) i (h i) := by
      rw [Core.score, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      unfold Core.edge Covariance.edge raw
      rw [← sum_eq_card_mul_ex_unif]
    _ = _ := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have e : h i = i := by simpa using hi
      simp [e, Covariance.edge]

/-- A bound for all support sizes, with the original relative mixing error. -/
theorem estimate {ε : ℝ} (hn : 2 ≤ n) (mix : μ.Mixes (Tuples n 2) ε)
    (X : Arr P n) {t : ℝ} (ht : 0 < t) (h : Perm (Fin n)) :
    2 * (1 - ε) * (h.support.card * ((mass X - centre X) / (n - 1 : ℝ))) ≤
      score X h + 2 * (t * mass X + μ.mean (err X) / t) := by
  have hc := (abs_le.mp (Covariance.tested_covariance mix hn (raw X) relabel h ht)).1
  have hs := raw_score X h
  rw [raw_mass, raw_centre, raw_err] at hc
  rw [raw_mass] at hs
  have hp : 0 < (Fintype.card (Input P n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hp).mp
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc,hs]

/-- Any permutation moving a fifth of the letters has a detectable score
once the array retains nonconstant mass and has sufficiently small error. -/
theorem lower (hn : Room n) (mix : μ.Mixes (Tuples n 2) (precision n 2))
    {X : Arr P n} {m A t : ℝ} (hm : 0 < m) (low : m ≤ mass X - centre X)
    (high : mass X ≤ A) (ht : 0 < t) (h : Perm (Fin n)) (supp : n ≤ 5 * h.support.card) :
    m / 4 ≤ score X h + 2 * (t * A + μ.mean (err X) / t) := by
  have hn' := hn.size
  have hp : 0 < (n : ℝ) - 1 := sub_pos.mpr hn.one
  have hs : (n : ℝ) ≤ 5 * h.support.card := by exact_mod_cast supp
  have hx : m / 5 ≤ h.support.card * ((mass X - centre X) / (n - 1 : ℝ)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    linarith only [hm, mul_le_mul_of_nonneg_right hs hm.le,
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg h.support.card)]
  have he : precision n 2 ≤ 1 / 100 := precision_small (by omega) (by decide)
  have hq := mul_le_mul_of_nonneg_right he ((by positivity : 0 ≤ m / 5).trans hx)
  have hc := estimate (by omega) mix X ht h
  linarith only [hm,hx,hq,hc,mul_le_mul_of_nonneg_left high ht.le]


end Diameter250.Faster.Independent.PairScore
end

/- Sharper/GridCouple.lean -/
/-!
# One coupling for all repeated grids

Condition on the K grids.  The letters in their lists, counted before
deduplication, number K * card P * l.  Resampling on their union fixes
every input picked in every grid, even when some of the lists repeat
letters.  No conditioning on successful detection is needed.  The exact
diagonal formula also allows an estimate by the occupied restrictions
when the ambient counting bound is too large.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.GridCouple
open Core
variable {n l K : ℕ} {P : Type} [Fintype P]

/-- Distinct letters across all lists in all grids. -/
def letters (z : Fin K → Grid P n l) : Finset (Fin n) :=
  univ.image (fun a : (Fin K × P) × Fin l => z a.1.1 a.1.2 a.2)

lemma letters_card (z : Fin K → Grid P n l) :
    (letters z).card ≤ K * Fintype.card P * l := by
  unfold letters
  apply card_image_le.trans
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma pick_mem (z : Fin K → Grid P n l) (k : Fin K) (i : Index P l) (c : P) :
    pick (z k) i c ∈ letters z :=
  mem_image.mpr ⟨((k,c),i c),mem_univ _,rfl⟩

def paired (S : Finset (A n)) (R : ℝ) (z : Fin K → Grid P n l) : Law (A n × A n) :=
  Resample.joint (words S R) (Resample.restrict (fun b : A n => b.val) (letters z))

open Classical in
lemma diagonal_exact (S : Finset (A n)) (R : ℝ) (z : Fin K → Grid P n l) :
    (paired S R z).pr (fun p => p.1 = p.2) =
      ((ball S R).image (Resample.restrict (fun b : A n => b.val) (letters z))).card /
        ((ball S R).card : ℝ) :=
  Resample.diagonal_exact (B := ball S R) ⟨1,one_ball _ _⟩
    (Resample.restrict (fun b : A n => b.val) (letters z))

theorem couple [NeZero n] (S : Finset (A n)) (R : ℝ) :
    ∃ J : (Fin K → Grid P n l) → Law (A n × A n), ∀ z,
      (J z).IsCoupling (words S R) (words S R) ∧
      (∀ p ∈ (J z).support, p.1 ∈ ball S R ∧ p.2 ∈ ball S R ∧
        ∀ k i, move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) ∧
      (J z).pr (fun p => p.1 = p.2) ≤
        (n:ℝ) ^ (K * Fintype.card P * l) / (ball S R).card := by
  refine ⟨paired S R, fun z => ?_⟩
  have h := Resample.on_letters (B := ball S R) ⟨1,one_ball _ _⟩
    (fun b : A n => b.val) (letters z)
  refine ⟨h.1, ?_, h.2.2.2.trans ?_⟩
  · intro p hp
    obtain ⟨hx,hy,agree⟩ := h.2.1 p hp
    refine ⟨hx,hy,fun k i => funext fun c => ?_⟩
    exact agree _ (pick_mem z k i c)
  · have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one (letters_card z)) (Nat.cast_nonneg _)

end Diameter250.Faster.Independent.GridCouple
end

/- Sharper/GridEnergy.lean -/
/-!
# Energy on repeated Cartesian grids

For the opening gap, use the coupling of GridCouple.couple on all lists at
once. Conditional on the lists, the two marginals are still the word law.
The grid estimate therefore needs no conditioning on the successful event
and holds for every tensor, including those produced by branching.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.GridEnergy
open Core

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]

/-- A uniformly selected cell in a uniform grid has the uniform input law.
This is also true for a specified cell. -/
theorem mean_avg (Y : Input P n → ℝ) :
    (unif (Grid P n l)).ex (avg Y) = (unif (Input P n)).ex Y := by
  unfold avg
  rw [Law.ex_comm _ _ (fun z i => Y (pick z i))]
  calc
    _ = (unif (Index P l)).ex (fun _ => (unif (Input P n)).ex Y) := by
      refine Law.ex_congr _ fun i => ?_
      exact congrArg (fun μ => μ.ex Y) (GridError.grid_uniform (X := Fin n) i)
    _ = _ := Law.ex_const _ _

theorem mean_many (Y : Input P n → ℝ) :
    (unif (Fin K → Grid P n l)).ex (many Y) = (unif (Input P n)).ex Y := by
  unfold many
  rw [Law.ex_comm _ _ (fun (z : Fin K → Grid P n l) k => avg Y (z k))]
  calc
    _ = (unif (Fin K)).ex (fun _ => (unif (Grid P n l)).ex (avg Y)) := by
      refine Law.ex_congr _ fun k => ?_
      rw [unif_pi (fun _ : Fin K => Grid P n l)]
      exact Law.ex_pi_apply (fun _ : Fin K => unif (Grid P n l)) k (avg Y)
    _ = _ := by rw [Law.ex_const, mean_avg]

def column (X : Arr P n) (b : A n) (u : Input P n) : ℝ :=
  GridError.err X move (fun g : A n => g.val) b u

/-- Pointwise in both the sampled lists and the agreeing pair. -/
theorem sampled_bound (X : Arr P n) (z : Fin K → Grid P n l) (b c : A n)
    (ha : ∀ k i, move b (pick (z k) i) = move c (pick (z k) i)) :
    sampled X z (c.val⁻¹ * b.val) ≤
      2 * many (column X b) z + 2 * many (column X c) z := by
  simp only [sampled, many, avg, ← Law.ex_sum, ← Law.ex_const_mul, ← Law.ex_add]
  refine Law.ex_mono _ fun k => Law.ex_mono _ fun i => ?_
  exact GridError.column_bound X move (fun g : A n => g.val)
    (pick (z k) i) b c (ha k i)

/-- The lists are kept fixed while each marginal is integrated. -/
theorem conditioned (X : Arr P n) (z : Fin K → Grid P n l)
    (μ : Law (A n)) (π : Law (A n × A n)) (hc : π.IsCoupling μ μ)
    (ha : ∀ p ∈ π.support, ∀ k i, move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) :
    π.ex (fun p => sampled X z (p.2.val⁻¹ * p.1.val)) ≤
      4 * μ.ex (fun b => many (column X b) z) := by
  let e (b : A n) := many (column X b) z
  calc
    _ ≤ π.ex (fun p => 2 * e p.1 + 2 * e p.2) :=
      π.ex_mono_support fun p hp => sampled_bound X z p.1 p.2 (ha p hp)
    _ = 4 * μ.ex e := by
      have fst : π.ex (fun p => e p.1) = μ.ex e := congrArg (·.ex e) hc.1
      have snd : π.ex (fun p => e p.2) = μ.ex e := congrArg (·.ex e) hc.2
      rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, fst, snd]
      ring

/-- The repeated-grid cost is at most four times the original defect.
Use the first two conclusions of GridCouple.couple for hc and ha. -/
theorem energy (S : Finset (A n)) (R : ℝ) (X : Arr P n)
    (J : (Fin K → Grid P n l) → Law (A n × A n))
    (hc : ∀ z, (J z).IsCoupling (words S R) (words S R))
    (ha : ∀ z, ∀ p ∈ (J z).support, ∀ k i,
      move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) :
    (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).ex (fun p => sampled X z (p.2.val⁻¹ * p.1.val))) ≤
      4 * (words S R).ex (err X) := by
  let ν := unif (Fin K → Grid P n l)
  apply (ν.ex_mono (fun z => conditioned X z (words S R) (J z) (hc z) (ha z))).trans_eq
  rw [ν.ex_const_mul, ν.ex_comm (words S R) (fun z b => many (column X b) z)]
  apply congrArg (fun c : ℝ => 4 * c)
  refine Law.ex_congr _ fun b => ?_
  exact mean_many (l := l) (K := K) (column X b)


end Diameter250.Faster.Independent.GridEnergy
end

/- Sharper/GridExclusion.lean -/
/-!
A quantitative version of the repeated-grid exclusion.

In the opening step take X to be the bounded array, or a capped or
branched array. Use A for the line bound, m for a surviving amount of
nonconstant mass and D for the bound on squared entries. The test only
needs lower estimates on the sampled squared differences. A bad grid
and a coinciding pair of words are paid for together under the original
joint law. In particular there is no conditioning of the energy estimate.

The general lemma averaged allows the fraction of coinciding words to
vary with the grid. The volume calculation is one sufficient criterion.
-/

noncomputable section
open Real Finset Equiv Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.GridExclusion
open Core

/-- A grid-dependent coupling may also be used. The inner event can be
correlated with failure of the grid test. -/
theorem averaged {Z W : Type*} (ν : Law Z) (J : Z → Law W)
    (bad : Z → Prop) (diag : W → Prop) (F : Z → W → ℝ) {c : ℝ}
    (hF : ∀ z p, 0 ≤ F z p)
    (fails : ν.pr bad + ν.ex (fun z => (J z).pr diag) ≤ 7/8)
    (test : ∀ z, ¬bad z → ∀ p ∈ (J z).support, ¬diag p → c ≤ 2 * F z p) :
    c ≤ 16 * ν.ex (fun z => (J z).ex (F z)) := by
  classical
  rcases le_total c 0 with hc | hc
  · exact hc.trans (mul_nonneg (by norm_num)
      (ν.ex_nonneg _ fun z => (J z).ex_nonneg _ (hF z)))
  have each (z : Z) :
      c * ((if ¬bad z then (1:ℝ) else 0) - (J z).pr diag) ≤
        2 * (J z).ex (F z) := by
    rw [← (J z).ex_const_mul, (J z).pr_eq]
    calc
      _ = (J z).ex (fun p => c * ((if ¬bad z then 1 else 0) -
          (if diag p then 1 else 0))) := by
        rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const]
      _ ≤ _ := by
        refine (J z).ex_mono_support fun p hp => ?_
        by_cases hg : ¬bad z
        · rw [ite_eq_left hg]
          by_cases hd : diag p
          · rw [ite_eq_left hd, sub_self, mul_zero]
            exact mul_nonneg (by norm_num) (hF z p)
          · rw [ite_eq_right hd, sub_zero, mul_one]
            exact test z hg p hp hd
        · rw [ite_eq_right hg]
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos hc
            (sub_nonpos.mpr (by split <;> norm_num)))
            (mul_nonneg (by norm_num) (hF z p))
  have h := ν.ex_mono each
  rw [Law.ex_const_mul, Law.ex_sub, ← Law.pr_eq, Law.pr_not, Law.ex_const_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left fails hc]

/-- Choice of Young parameter in the score estimate.
There is no volume factor in the final bound. -/
lemma scalar {m a b v : ℝ} (hm : 0 < m) (hma : m ≤ a) (hb : 0 ≤ b)
    (h : m/4 - m/16 - 2 * (m/(32*a)*a + v/(m/(32*a))) ≤ 64*b) :
    m^2 / (512*a) ≤ b+v := by
  have ha := hm.trans_le hma
  have first : m/(32*a)*a = m/32 := by field_simp
  have last : v/(m/(32*a))*m = v*(32*a) := by field_simp
  have h' : m/8 - 2 * (v/(m/(32*a))) ≤ 64*b := by linarith only [h, first]
  have H := mul_le_mul_of_nonneg_right h' hm.le
  rw [sub_mul, mul_assoc 2, last] at H
  rw [div_le_iff₀ (by positivity)]
  linarith only [H, mul_le_mul_of_nonneg_right hma hb]

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]
  {S B : Finset (A n)} {μ : Babai.Law B} {X : Arr P n} {R m A D : ℝ}

lemma score_bound {η : ℝ} {z : Fin K → Grid P n l}
    (hg : good X η z) (h : Perm (Fin n)) :
    score X h ≤ 2 * sampled X z h + η := by
  have H := sum_le_sum (s := univ) (fun i _ => hg i (h i))
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))] at H
  exact H

omit [NeZero n] in
lemma sampled_nonneg (z : Fin K → Grid P n l) (h : Perm (Fin n)) :
    0 ≤ sampled X z h := by
  unfold sampled many avg Core.dif
  exact sum_nonneg fun _ _ => Law.ex_nonneg _ _ fun _ =>
    Law.ex_nonneg _ _ fun _ => sq_nonneg _

lemma err_nonneg (X : Arr P n) (g : Babai.Alt.A n) : 0 ≤ err X g :=
  Law.ex_nonneg _ _ fun _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Energy barrier for arbitrary agreeing couplings with the stated
average bound on coincidences. -/
theorem of_estimates (far : NeedsMixing S) (hr : 0 ≤ R)
    (short : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2))
    (hm : 0 < m) (hma : m ≤ A)
    (J : (Fin K → Grid P n l) → Law (Babai.Alt.A n × Babai.Alt.A n))
    (mem : ∀ z, ∀ p ∈ (J z).support, p.1 ∈ ball S R ∧ p.2 ∈ ball S R)
    (fails : (unif (Fin K → Grid P n l)).pr (fun z => ¬ good X (m/16) z) +
      (unif (Fin K → Grid P n l)).ex (fun z => (J z).pr (fun p => p.1 = p.2)) ≤ 7/8)
    (energy : (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).ex (fun p => sampled X z (p.2.val⁻¹ * p.1.val))) ≤
      4 * (words S R).ex (err X))
    (lower : ∀ h : Perm (Fin n), n ≤ 5 * h.support.card →
      m/4 ≤ score X h + 2 * (m/(32*A)*A + μ.mean (err X)/(m/(32*A)))) :
    m^2 / (512*A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  apply scalar hm hma ((words S R).ex_nonneg _ (err_nonneg X))
  have test (z : Fin K → Grid P n l) (hz : ¬¬ good X (m/16) z)
      (p : Babai.Alt.A n × Babai.Alt.A n) (hp : p ∈ (J z).support) (ne : ¬ p.1 = p.2) :
      m/4 - m/16 - 2 * (m/(32*A)*A + μ.mean (err X)/(m/(32*A))) ≤
        2 * sampled X z (p.2.val⁻¹ * p.1.val) := by
    have len := mem_ball_mul hr hr (mem_ball_inv (mem z p hp).2) (mem z p hp).1
    rw [two_mul] at short
    have supp := far (p.2⁻¹ * p.1) (ball_mono short len)
      (fun e => ne (inv_mul_eq_one.mp e).symm)
    have lo := lower (p.2.val⁻¹ * p.1.val) supp.le
    have hi := score_bound (not_not.mp hz) (p.2.val⁻¹ * p.1.val)
    linarith only [lo, hi]
  have price := averaged (unif (Fin K → Grid P n l)) J (fun z => ¬ good X (m/16) z)
    (fun p => p.1 = p.2) (fun z p => sampled X z (p.2.val⁻¹ * p.1.val))
    (fun z _ => sampled_nonneg z _) fails test
  linarith only [price, energy]

open Classical in
/-- Smaller word balls suffice if their occupied restrictions are few on
average. A restriction with a singleton fibre contributes its full mass.
No uniform bound over the individual choices of lists is required. -/
theorem of_occupied (far : NeedsMixing S) (hr : 0 ≤ R)
    (short : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2))
    (hm : 0 < m) (hma : m ≤ A)
    (tail : (unif (Fin K → Grid P n l)).pr (fun z => ¬good X (m/16) z) ≤ 1/4)
    (occupied : (unif (Fin K → Grid P n l)).ex (fun z =>
      ((ball S R).image (Resample.restrict (fun b : Babai.Alt.A n => b.val)
        (GridCouple.letters z))).card / ((ball S R).card : ℝ)) ≤ 5/8)
    (lower : ∀ h : Perm (Fin n), n ≤ 5 * h.support.card →
      m/4 ≤ score X h + 2 * (m/(32*A)*A + μ.mean (err X)/(m/(32*A)))) :
    m^2 / (512*A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  have pair (z : Fin K → Grid P n l) := Resample.on_letters (B := ball S R)
    ⟨1,one_ball _ _⟩ (fun b : Babai.Alt.A n => b.val) (GridCouple.letters z)
  refine of_estimates far hr short hm hma (GridCouple.paired S R (K:=K) (P:=P) (l:=l))
    (fun z p hp => ⟨((pair z).2.1 p hp).1, ((pair z).2.1 p hp).2.1⟩)
    ?_ ?_ lower
  · simp only [GridCouple.diagonal_exact]
    linarith only [tail, occupied]
  · refine GridEnergy.energy S R X _ (fun z => (pair z).1) ?_
    intro z p hp k i
    exact funext fun c => ((pair z).2.1 p hp).2.2 _ (GridCouple.pick_mem z k i c)

/-- The estimate with the crude counting bound on restriction patterns. -/
theorem of_volume (far : NeedsMixing S) (hr : 0 ≤ R)
    (short : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2))
    (vol : (n:ℝ)^(K * Fintype.card P * l) / (ball S R).card ≤ 1/4)
    (hm : 0 < m) (hma : m ≤ A)
    (tail : (unif (Fin K → Grid P n l)).pr (fun z => ¬good X (m/16) z) ≤ 1/4)
    (lower : ∀ h : Perm (Fin n), n ≤ 5 * h.support.card →
      m/4 ≤ score X h + 2 * (m/(32*A)*A + μ.mean (err X)/(m/(32*A)))) :
    m^2 / (512*A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  obtain ⟨J,hJ⟩ := GridCouple.couple (P:=P) (l:=l) (K:=K) S R
  have energy := GridEnergy.energy S R X J (fun z => (hJ z).1)
    (fun z p hp => ((hJ z).2.1 p hp).2.2)
  refine of_estimates far hr short hm hma J
    (fun z p hp => ⟨((hJ z).2.1 p hp).1, ((hJ z).2.1 p hp).2.1⟩) ?_ energy lower
  have diag : (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).pr (fun p => p.1 = p.2)) ≤ 1/4 :=
    Law.ex_le_const _ fun z => (hJ z).2.2.trans vol
  linarith only [tail, diag]


variable [DecidableEq P] [Nonempty P]

/-- Exclusion for a bounded array in Section 5. It is enough to use
η = m/16 in the single-grid variance test. The stronger constant 512
is available in of_volume. -/
theorem exclude (hn : Room n) (far : NeedsMixing S) (hr : 0 ≤ R)
    (short : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2))
    (vol : (n:ℝ)^(K * Fintype.card P * l) / (ball S R).card ≤ 1/4)
    (mix : μ.Mixes (Tuples n 2) (precision n 2))
    (line : lines X A) (hD : ∀ z i, X z i ^ 2 ≤ D)
    (hA : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1)
    (low : m ≤ mass X - centre X)
    (size : (Fintype.card P : ℝ) * (4*A)^2 / (l:ℝ) +
      16*D*A*(n:ℝ) / (l:ℝ)^Fintype.card P ≤ (m/16)^2/16)
    (conf : (n:ℝ)^2*(1/2:ℝ)^K ≤ 1/4) :
    m^2 / (10^6 * A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hd : 0 ≤ D := (sq_nonneg _).trans (hD (fun _ => 0) 0)
  have high : mass X ≤ A := Law.ex_le_const _ line.1
  have tail := GridTail.grid_tail (l:=l) (K:=K) line hD ha.le hd
    (by positivity : 0 < m/16) size conf
  have lower := PairScore.lower hn mix hm low high (by positivity : 0 < m/(32*A))
  refine le_trans ?_ (of_volume far hr short vol hm (hm1.trans hA) tail lower)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) ha.le)


end Diameter250.Faster.Independent.GridExclusion
end

/- Sharper/MotionTest.lean -/
/-!
Section 5 with an arbitrary motion fraction ρ. For the fixed-degree
proposition use ρ = min ε 1. The detected amount of nonconstant mass
is ρ*m. Use that amount both for the grid tolerance and for the Young
parameter. The energy and failure estimates use the original word law.
-/

noncomputable section
open Finset Equiv Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.MotionTest
open Core

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]
  {S B : Finset (A n)} {μ : Babai.Law B} {X : Arr P n} {R m A D ρ : ℝ}

/-- The pair comparison detects a displacement on ρ of the letters.
The relative error of the pair law is not divided by ρ. -/
theorem lower (hn : Room n) (mix : μ.Mixes (Tuples n 2) (precision n 2))
    (hρ : 0 < ρ) (hm : 0 < m) (low : m ≤ mass X - centre X) (high : mass X ≤ A)
    {t : ℝ} (ht : 0 < t) (h : Perm (Fin n)) (supp : ρ * (n:ℝ) ≤ (h.support.card:ℝ)) :
    ρ*m / 4 ≤ Core.score X h + 2 * (t * A + μ.mean (err X) / t) := by
  have hn' := hn.size
  have hx : ρ*m ≤ h.support.card * ((mass X - centre X) / (n - 1 : ℝ)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sub_pos.mpr hn.one)).mpr
    linarith only [mul_pos hρ hm, mul_le_mul_of_nonneg_right supp hm.le,
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg h.support.card)]
  have he : precision n 2 ≤ 1 / 100 := precision_small (by omega) (by decide)
  have hq := mul_le_mul_of_nonneg_right he ((mul_pos hρ hm).le.trans hx)
  have hc := PairScore.estimate (by omega) mix X ht h
  linarith only [mul_pos hρ hm,hx,hq,hc,mul_le_mul_of_nonneg_left high ht.le]

variable [DecidableEq P] [Nonempty P]

/-- Repeated grids exclude a bounded almost invariant array whenever
every nonidentity quotient of two words moves at least ρ*n letters. -/
theorem exclude (hn : Room n) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 ≤ R)
    (motion : ∀ g ∈ ball S (2*R), g ≠ 1 → ρ * (n:ℝ) ≤ (g.val.support.card:ℝ))
    (vol : (n:ℝ)^(K * Fintype.card P * l) / (ball S R).card ≤ 1/4)
    (mix : μ.Mixes (Tuples n 2) (precision n 2))
    (line : lines X A) (hD : ∀ z i, X z i ^ 2 ≤ D)
    (hA : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1)
    (low : m ≤ mass X - centre X)
    (size : (Fintype.card P : ℝ) * (4*A)^2 / (l:ℝ) +
      16*D*A*(n:ℝ) / (l:ℝ)^Fintype.card P ≤ (ρ*m/16)^2/16)
    (conf : (n:ℝ)^2*(1/2:ℝ)^K ≤ 1/4) :
    (ρ*m)^2 / (10^6 * A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hd : 0 ≤ D := (sq_nonneg _).trans (hD (fun _ => 0) 0)
  have high : mass X ≤ A := Law.ex_le_const _ line.1
  have tail := GridTail.grid_tail (l:=l) (K:=K) line hD ha.le hd
    (by positivity : 0 < ρ*m/16) size conf
  obtain ⟨J,hJ⟩ := GridCouple.couple (P:=P) (l:=l) (K:=K) S R
  have energy := GridEnergy.energy S R X J (fun z => (hJ z).1)
    (fun z p hp => ((hJ z).2.1 p hp).2.2)
  have diag : (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).pr (fun p => p.1 = p.2)) ≤ 1/4 :=
    Law.ex_le_const _ fun z => (hJ z).2.2.trans vol
  have bound (z : Fin K → Grid P n l) (hz : ¬¬ good X (ρ*m/16) z)
      (p : Babai.Alt.A n × Babai.Alt.A n) (hp : p ∈ (J z).support) (ne : ¬ p.1 = p.2) :
      ρ*m/4 - ρ*m/16 - 2 * (ρ*m/(32*A)*A + μ.mean (err X)/(ρ*m/(32*A))) ≤
        2 * sampled X z (p.2.val⁻¹ * p.1.val) := by
    obtain ⟨h₁,h₂,_⟩ := (hJ z).2.1 p hp
    have len := mem_ball_mul hr hr (mem_ball_inv h₂) h₁
    rw [← two_mul] at len
    have supp := motion (p.2⁻¹ * p.1) len (fun e => ne (inv_mul_eq_one.mp e).symm)
    have lo := lower hn mix hρ hm low high (by positivity : 0 < ρ*m/(32*A))
      (p.2.val⁻¹ * p.1.val) supp
    have hi := GridExclusion.score_bound (not_not.mp hz) (p.2.val⁻¹ * p.1.val)
    linarith only [lo,hi]
  have price := GridExclusion.averaged (unif (Fin K → Grid P n l)) J
    (fun z => ¬ good X (ρ*m/16) z) (fun p => p.1 = p.2)
    (fun z p => sampled X z (p.2.val⁻¹ * p.1.val))
    (fun z _ => GridExclusion.sampled_nonneg z _) (by linarith only [tail,diag]) bound
  have hma : ρ*m ≤ A := (mul_le_of_le_one_left hm.le hρ1).trans (hm1.trans hA)
  refine le_trans ?_ (GridExclusion.scalar (mul_pos hρ hm) hma
    ((words S R).ex_nonneg _ (GridExclusion.err_nonneg X)) (v:=μ.mean (err X))
    (by linarith only [price, energy]))
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) ha.le)

end Diameter250.Faster.Independent.MotionTest
end

/- Sharper/ThinCouple.lean -/
/-! Weighted resampling on the letters of all grids at once. -/
noncomputable section
open Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinCouple
open Core

variable {n l K : ℕ} {P : Type} [Fintype P]

/-- Record the image of each list entry, allowing the same letter to occur
several times. Agreement of these records gives agreement at every grid cell. -/
theorem couple [NeZero n] (b : Law (A n)) {M : ℝ} (atoms : ∀ g, b.mass g ≤ M) :
    ∃ J : (Fin K → Grid P n l) → Law (A n × A n), ∀ z,
      (J z).IsCoupling b b ∧
      (∀ p ∈ (J z).support, p.1 ∈ b.support ∧ p.2 ∈ b.support ∧
        ∀ k i, move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) ∧
      (J z).pr (fun p => p.1 = p.2) ≤ (n:ℝ) ^ (K * Fintype.card P * l) * M := by
  classical
  let record (z : Fin K → Grid P n l) (g : A n) (a : (Fin K × P) × Fin l) :=
    g.val (z a.1.1 a.1.2 a.2)
  refine ⟨fun z => Resample.joint b (record z), fun z =>
    ⟨Resample.coupling b (record z), ?_, ?_⟩⟩
  · rintro ⟨g,h⟩ hp
    obtain ⟨hg,hh,agree⟩ := Resample.mem_joint.mp hp
    refine ⟨hg,hh,fun k i => funext fun c => ?_⟩
    exact congrFun agree ((k,c),i c)
  · have diag := WeightedDiagonal.diagonal b (record z) M atoms
    simpa only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow] using diag

end Diameter250.Faster.Independent.ThinCouple
end

/- Sharper/ThinEnergy.lean -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinEnergy
open Core GridEnergy

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]

/-- If the two marginals given each grid equal the same law, the expected
sampled discrepancy is at most four times the original defect. -/
theorem energy (b : Law (A n)) (X : Arr P n)
    (J : (Fin K → Grid P n l) → Law (A n × A n))
    (hc : ∀ z, (J z).IsCoupling b b)
    (ha : ∀ z, ∀ p ∈ (J z).support, ∀ k i,
      move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) :
    (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).ex (fun p => sampled X z (p.2.val⁻¹ * p.1.val))) ≤
      4 * b.ex (err X) := by
  let ν := unif (Fin K → Grid P n l)
  apply (ν.ex_mono (fun z => conditioned X z b (J z) (hc z) (ha z))).trans_eq
  rw [ν.ex_const_mul, ν.ex_comm b (fun z g => many (column X g) z)]
  apply congrArg (fun c : ℝ => 4 * c)
  refine Law.ex_congr _ fun g => ?_
  exact mean_many (l := l) (K := K) (column X g)


end Diameter250.Faster.Independent.ThinEnergy
end

/- Sharper/ThinExclude.lean -/
/-! The repeated grid test for a weighted law keeps both marginals
unchanged even when all of the sampled lists are fixed. -/

noncomputable section
open Finset Equiv Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinExclude
open Core

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]
  {b : Law (A n)} {B : Finset (A n)} {μ : Babai.Law B} {X : Arr P n} {M m A D ρ : ℝ}

variable [DecidableEq P] [Nonempty P]

/-- Repeated grids exclude a bounded almost invariant array whenever
every nonidentity quotient of two support points moves at least ρ*n letters. -/
theorem exclude (hn : Room n) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (atoms : ∀ g, b.mass g ≤ M)
    (motion : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      ρ * (n:ℝ) ≤ ((h⁻¹ * g).val.support.card:ℝ))
    (vol : (n:ℝ)^(K * Fintype.card P * l) * M ≤ 1/4)
    (mix : μ.Mixes (Tuples n 2) (precision n 2))
    (line : lines X A) (hD : ∀ z i, X z i ^ 2 ≤ D)
    (hA : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1)
    (low : m ≤ mass X - centre X)
    (size : (Fintype.card P : ℝ) * (4*A)^2 / (l:ℝ) +
      16*D*A*(n:ℝ) / (l:ℝ)^Fintype.card P ≤ (ρ*m/16)^2/16)
    (conf : (n:ℝ)^2*(1/2:ℝ)^K ≤ 1/4) :
    (ρ*m)^2 / (512 * A) ≤ b.ex (err X) + μ.mean (err X) := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hd : 0 ≤ D := (sq_nonneg _).trans (hD (fun _ => 0) 0)
  have high : mass X ≤ A := Law.ex_le_const _ line.1
  have tail := GridTail.grid_tail (l:=l) (K:=K) line hD ha.le hd
    (by positivity : 0 < ρ*m/16) size conf
  obtain ⟨J,hJ⟩ := ThinCouple.couple (P:=P) (l:=l) (K:=K) b atoms
  have energy := ThinEnergy.energy b X J (fun z => (hJ z).1)
    (fun z p hp => ((hJ z).2.1 p hp).2.2)
  have diag : (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).pr (fun p => p.1 = p.2)) ≤ 1/4 :=
    Law.ex_le_const _ fun z => (hJ z).2.2.trans vol
  have bound (z : Fin K → Grid P n l) (hz : ¬¬ good X (ρ*m/16) z)
      (p : Babai.Alt.A n × Babai.Alt.A n) (hp : p ∈ (J z).support) (ne : ¬ p.1 = p.2) :
      ρ*m/4 - ρ*m/16 - 2 * (ρ*m/(32*A)*A + μ.mean (err X)/(ρ*m/(32*A))) ≤
        2 * sampled X z (p.2.val⁻¹ * p.1.val) := by
    obtain ⟨h₁,h₂,_⟩ := (hJ z).2.1 p hp
    have supp := motion p.1 h₁ p.2 h₂ ne
    have lo := MotionTest.lower hn mix hρ hm low high (by positivity : 0 < ρ*m/(32*A))
      (p.2.val⁻¹ * p.1.val) supp
    have hi := GridExclusion.score_bound (not_not.mp hz) (p.2.val⁻¹ * p.1.val)
    linarith only [lo,hi]
  have price := GridExclusion.averaged (unif (Fin K → Grid P n l)) J
    (fun z => ¬ good X (ρ*m/16) z) (fun p => p.1 = p.2)
    (fun z p => sampled X z (p.2.val⁻¹ * p.1.val))
    (fun z _ => GridExclusion.sampled_nonneg z _) (by linarith only [tail,diag]) bound
  have hma : ρ*m ≤ A := (mul_le_of_le_one_left hm.le hρ1).trans (hm1.trans hA)
  exact GridExclusion.scalar (mul_pos hρ hm) hma
    (b.ex_nonneg _ (GridExclusion.err_nonneg X)) (v:=μ.mean (err X))
    (by linarith only [price, energy])

end Diameter250.Faster.Independent.ThinExclude
end

/- Sharper/GridPrice.lean -/
/-!
In the repeated grid take q to be the number of input positions and D to
bound the squared entries. Use the first alternative of grid_price after
clipping and the second for at least four inputs. The sparse estimates
control the constant projection after joining two thresholded copies.
-/
noncomputable section
open Filter Real
open scoped Topology
namespace Diameter250.Faster.Independent.GridPrice
open Diameter250.Faster.Independent.Core

private lemma small (C : ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-a) ≤ ε := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have h' := h.const_mul C
  rw [mul_zero] at h'
  exact (h'.eventually (gt_mem_nhds hε)).mono fun _ hx => le_of_lt hx

private lemma diagonal {n l q r : ℕ} {A D C a b : ℝ}
    (hn : 1 ≤ (n : ℝ)) (ha : 0 < a) (hl : (n : ℝ)^a ≤ (l : ℝ))
    (hr : r ≤ q) (hA : 0 ≤ A) (hD : 0 ≤ D) (hd : D ≤ C * (n : ℝ)^(-b)) :
    16 * D * A * n / (l : ℝ)^q ≤
      (16 * C * A) * (n : ℝ)^(-(a * (r : ℝ) + b - 1)) := by
  have hp : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have he : ((n : ℝ)^a)^r ≤ (l : ℝ)^q :=
    (pow_le_pow_left₀ (rpow_pos_of_pos hp a).le hl r).trans
      (pow_le_pow_right₀ ((one_le_rpow hn ha.le).trans hl) hr)
  calc
    _ ≤ 16 * D * A * n / ((n : ℝ)^a)^r :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) he
    _ ≤ 16 * (C * (n : ℝ)^(-b)) * A * n / ((n : ℝ)^a)^r := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 16)) hA) hp.le)
        (by positivity)
    _ = 16 * C * A * ((n : ℝ)^(-b) * n / ((n : ℝ)^a)^r) := by ring
    _ = _ := by
      rw [← rpow_add_one hp.ne', ← rpow_mul_natCast hp.le, ← rpow_sub hp]
      ring_nf

variable {q : ℕ} {A η a b : ℝ}

/-- The variance estimate works for any grid exponent a with
    4a > 1 and any clipping exponent b with 2a + b > 1. -/
theorem grid_price_of_exponents (hq : 2 ≤ q) (hη : 0 < η) (hA : 1 ≤ A)
    (h4 : 1 < 4 * a) (h2 : 1 < 2 * a + b) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, (n : ℝ)^a ≤ (l : ℝ) →
      ∀ D : ℝ, 0 ≤ D → (D ≤ (n : ℝ)^(-b) ∨ (4 ≤ q ∧ D ≤ A)) →
        (q : ℝ) * (4 * A)^2 / l + 16 * D * A * n / (l : ℝ)^q ≤ η^2/16 := by
  have ha : 0 < a := by linarith only [h4]
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hε : 0 < η^2/32 := by positivity
  have e2 : 0 < a * ((2 : ℕ) : ℝ) + b - 1 := by
    push_cast
    linarith only [h2]
  have e4 : 0 < a * ((4 : ℕ) : ℝ) + 0 - 1 := by
    push_cast
    linarith only [h4]
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    small ((q : ℝ) * (4*A)^2) ha hε, small (16 * 1 * A) e2 hε,
    small (16 * A * A) e4 hε] with n hn h₁ h₂ h₄
  intro l hl D hD h
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have first : (q : ℝ) * (4 * A)^2 / l ≤ η^2/32 := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans
    rwa [rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv] at h₁
  have second : 16 * D * A * n / (l : ℝ)^q ≤ η^2/32 := by
    rcases h with h | ⟨hr,h⟩
    · exact (diagonal (b:=b) (C:=1) hn' ha hl hq hA' hD (by simpa using h)).trans h₂
    · exact (diagonal (b:=0) (C:=A) hn' ha hl hr hA' hD (by simpa using h)).trans h₄
  linarith only [first, second]

theorem grid_price (hq : 2 ≤ q) (hη : 0 < η) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, let l := ⌈(n : ℝ)^(251/1000 : ℝ)⌉₊;
      ∀ D : ℝ, 0 ≤ D → (D ≤ (n : ℝ)^(-(499/1000 : ℝ)) ∨ (4 ≤ q ∧ D ≤ A)) →
        (q : ℝ) * (4 * A)^2 / l + 16 * D * A * n / (l : ℝ)^q ≤ η^2/16 := by
  filter_upwards [grid_price_of_exponents (a:=251/1000) (b:=499/1000)
    hq hη hA (by norm_num) (by norm_num)] with n h
  exact h _ (Nat.le_ceil _)

/-- A fixed multiplicative factor is harmless whenever 2b < 1. -/
theorem sparse_price_of_exponent (A C : ℝ) (hη : 0 < η) (hb : 2*b < 1) :
    ∀ᶠ n : ℕ in atTop, (A / (n : ℝ)^(-b))^2 / n * C ≤ η := by
  have h : 0 < 1 - b * ((2 : ℕ) : ℝ) := by
    push_cast
    linarith only [hb]
  filter_upwards [eventually_gt_atTop (0 : ℕ), small (A^2 * C) h hη] with n hn e
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ = A^2 * C * (((n : ℝ)^b)^2 / n) := by
      rw [rpow_neg hp.le, div_inv_eq_mul]
      ring
    _ = A^2 * C * (n : ℝ)^(-(1 - b * ((2 : ℕ) : ℝ))) := by
      rw [← rpow_mul_natCast hp.le, ← rpow_sub_one hp.ne', neg_sub]
    _ ≤ η := e

theorem sparse_price (A : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (A / (n : ℝ)^(-(499/1000 : ℝ)))^2 / n * A^2 ≤ η :=
  sparse_price_of_exponent A (A^2) hη (by norm_num)

theorem sparse_ratio (A : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (A / (n : ℝ)^(-(499/1000 : ℝ)))^2 / n ≤ η := by
  simpa only [mul_one] using sparse_price_of_exponent (b:=499/1000) A 1 hη (by norm_num)

end Diameter250.Faster.Independent.GridPrice
end
