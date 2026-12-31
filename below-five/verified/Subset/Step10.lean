import Subset.Step09

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/KerError.lean -/
/-!
In the sparse-column construction let H = ker X τ with τ = n^(β-1).
The estimates below transfer the squared relabelling error of X to the
mean absolute error of H. They hold for the word ball and separately for
the pair law, with no dependence on τ, the number of inputs or n.
-/

noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.KerError
open Diameter250.Faster.Independent.Core

variable {P : Type} [Fintype P] {n : ℕ} [NeZero n]
variable {X : Arr P n} {τ t M : ℝ}

/-- A pointwise version of the bound which remains linear in both masses. -/
lemma coordinate (a b τ : ℝ) (ht : 0 < t) :
    |max 0 (a^2 - τ) - max 0 (b^2 - τ)| ≤
      t / 2 * a^2 + t / 2 * b^2 + (a - b)^2 / t := by
  have cutoff : |max 0 (a^2 - τ) - max 0 (b^2 - τ)| ≤ |a^2 - b^2| := by
    rw [max_comm 0 (a^2 - τ), max_comm 0 (b^2 - τ)]
    apply (abs_max_sub_max_le_abs (a^2 - τ) (b^2 - τ) 0).trans_eq
    congr 1
    ring
  have bound : |t * (a^2 - b^2)| ≤ t^2 / 2 * a^2 + t^2 / 2 * b^2 + (a - b)^2 := by
    rw [abs_le]
    constructor
    · linarith only [sq_nonneg (t*a + (a-b)), sq_nonneg (t*b + (a-b))]
    · linarith only [sq_nonneg (t*a - (a-b)), sq_nonneg (t*b - (a-b))]
  rw [abs_mul, abs_of_pos ht] at bound
  apply cutoff.trans
  apply (mul_le_mul_iff_right₀ ht).mp
  exact bound.trans_eq (by field_simp)

/-- The same relabelling permutes all input tuples and all output indices. -/
lemma shift_mass (X : Arr P n) (g : A n) : mass (shift X g) = mass X := by
  let e : Input P n ≃ Input P n := Equiv.arrowCongr (Equiv.refl P) g.val
  calc
    _ = (unif (Input P n)).ex (fun z => ∑ i, X (move g z) i ^ 2) := by
      apply Law.ex_congr
      intro z
      exact Equiv.sum_comp g.val (fun i => X (move g z) i ^ 2)
    _ = mass X := ex_unif_equiv e (fun z => ∑ i, X z i ^ 2)

/-- Two arrays may be compared even when neither is a relabelling of the other. -/
theorem difference (X Y : Arr P n) (τ : ℝ) (ht : 0 < t) :
    (unif (Input P n)).ex (fun z => ∑ i, |ker X τ z i - ker Y τ z i|) ≤
      t / 2 * mass X + t / 2 * mass Y + Core.dist X Y / t := by
  unfold mass Core.dist
  rw [← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_div_const, ← Law.ex_add, ← Law.ex_add]
  refine Law.ex_mono _ fun z => ?_
  rw [mul_sum, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun i _ => coordinate (X z i) (Y z i) τ ht

/-- The truncation threshold may vary independently of the energy parameter. -/
theorem variation_ker (hM : mass X ≤ M) (ht : 0 < t) (g : A n) :
    variation (ker X τ) g ≤ t * M + err X g / t := by
  have h := difference X (shift X g) τ ht
  rw [shift_mass] at h
  exact h.trans (add_le_add_left
    (show t / 2 * mass X + t / 2 * mass X ≤ t * M by
      linarith only [mul_le_mul_of_nonneg_left hM ht.le]) _)

/-- This averaging step also applies to a conditioned law on words. -/
theorem ex_ker (hM : mass X ≤ M) (ht : 0 < t) (μ : Law (A n)) :
    μ.ex (variation (ker X τ)) ≤ t * M + μ.ex (err X) / t := by
  calc
    _ ≤ μ.ex (fun g => t * M + err X g / t) := μ.ex_mono (variation_ker hM ht)
    _ = _ := by rw [Law.ex_add, Law.ex_const, Law.ex_div_const]

theorem words_ker (hM : mass X ≤ M) (ht : 0 < t) (S : Finset (A n)) (R : ℝ) :
    (words S R).ex (variation (ker X τ)) ≤ t * M + (words S R).ex (err X) / t :=
  ex_ker hM ht (words S R)

theorem law_ker {B : Finset (A n)} (hM : mass X ≤ M) (ht : 0 < t) (μ : Babai.Law B) :
    μ.mean (variation (ker X τ)) ≤ t * M + μ.mean (err X) / t := by
  calc
    _ ≤ μ.mean ((fun _ => t * M) + t⁻¹ • err X) := by
      apply μ.mono
      intro g _
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using
        variation_ker (τ := τ) hM ht g
    _ = _ := by rw [map_add, μ.const, map_smul, smul_eq_mul, div_eq_inv_mul]

/-- Optimise the linear inequality without dividing by the error, which may vanish. -/
lemma optimize {V E : ℝ} (hM : 0 < M) (h : ∀ t : ℝ, 0 < t → V ≤ t * M + E / t) :
    V ≤ 2 * Real.sqrt (M * E) := by
  rcases le_or_gt V 0 with hv | hv
  · exact hv.trans (by positivity)
  have ht : 0 < V / (2*M) := by positivity
  have a := h _ ht
  rw [show V / (2*M) * M = V / 2 by field_simp] at a
  have d := (le_div_iff₀ ht).mp (show V / 2 ≤ E / (V / (2*M)) by linarith only [a])
  rw [← mul_div_assoc] at d
  have b := (div_le_iff₀ (by positivity : 0 < 2*M)).mp d
  have sq : (V / 2)^2 ≤ M * E := by linarith only [b]
  linarith only [Real.le_sqrt_of_sq_le sq]

theorem words_ker_sqrt (hM : mass X ≤ M) (hp : 0 < M) (S : Finset (A n)) (R : ℝ) :
    (words S R).ex (variation (ker X τ)) ≤ 2 * Real.sqrt (M * (words S R).ex (err X)) :=
  optimize hp (fun _ ht => words_ker hM ht S R)

theorem law_ker_sqrt {B : Finset (A n)} (hM : mass X ≤ M) (hp : 0 < M) (μ : Babai.Law B) :
    μ.mean (variation (ker X τ)) ≤ 2 * Real.sqrt (M * μ.mean (err X)) :=
  optimize hp (fun _ ht => law_ker hM ht μ)


end Diameter250.Faster.Independent.KerError
end

/- Sharper/RaiseChange.lean -/
/-! Variation of the doubly clipped square after normalising the output measure. -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.RaiseChange
open Core StarBase

private lemma coord {r : ℝ} (hr : 0 < r) (x y T W : ℝ) :
    |min (max 0 (r * x ^ 2 - T)) W - min (max 0 (r * y ^ 2 - T)) W| ≤
      r * |max 0 (x ^ 2 - T / r) - max 0 (y ^ 2 - T / r)| := by
  have h (z : ℝ) : max 0 (r * z ^ 2 - T) = r * max 0 (z ^ 2 - T / r) := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, mul_sub, mul_div_cancel₀ T hr.ne']
  rw [h x, h y]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← mul_sub, abs_mul, abs_of_pos hr]
  · rw [sub_self, abs_zero]
    positivity

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] {X : Arr P n} {L T W : ℝ}

theorem compare (X : Arr P n) (T W : ℝ) (g : A n) :
    changeF (fun z a => min (max 0 ((n:ℝ) * X z a ^ 2 - T)) W) g ≤
      variation (ker X (T / n)) g := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine Law.ex_mono _ fun z => ?_
  rw [ex_unif, Fintype.card_fin, div_le_iff₀ hn, mul_comm _ (n : ℝ), mul_sum]
  exact sum_le_sum fun i _ => coord hn (X z i) (shift X g z i) T W

theorem «change» [DecidableEq P] (hx : lines X L) (μ : Law (A n)) :
    μ.ex (changeF (fun z a => min (max 0 ((n:ℝ) * X z a ^ 2 - T)) W)) ≤
      2 * Real.sqrt (L * μ.ex (err X)) := by
  rcases le_or_gt L 0 with h | h
  · have hz (z : Input P n) (a : Fin n) : X z a ^ 2 = 0 := by
      exact le_antisymm ((single_le_sum (f := fun i => X z i ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ a)).trans ((hx.1 z).trans h)) (sq_nonneg _)
    refine le_trans (b := (0:ℝ)) (μ.ex_le_const fun g => ?_) (by positivity)
    unfold changeF shift
    simp only [hz, sub_self, abs_zero, Law.ex_const, le_refl]
  · have hm : mass X ≤ L := Law.ex_le_const _ hx.1
    refine (μ.ex_mono (compare X T W)).trans ?_
    exact KerError.optimize h (fun _ ht => KerError.ex_ker hm ht μ)

end Diameter250.Faster.Independent.RaiseChange
end

/- Sharper/RaiseTransport.lean -/
noncomputable section
open Babai.Alt
namespace Diameter250.Faster.Independent.RaiseTransport
open Core StarBase

/-- Each law uses half of the error budget for the lifted array. -/
theorem transport {n : ℕ} [NeZero n] {P Q : Type} [Fintype P] [Fintype Q]
    {Y : Arr Q n} {F : Arr P n} {C δ ε : ℝ} {m q : ℕ} {b V : Law (A n)}
    (hC : 0 ≤ C)
    (hp : (2:ℝ) ^ (m*q) * (C ^ (m - 1) * m * δ) ≤ ε / 2)
    (hb : b.ex (changeF F) ≤ δ) (hv : V.ex (changeF F) ≤ δ)
    (herr : ∀ g : A n, err Y g ≤ 2 ^ (m*q) * (C ^ (m - 1) * m * changeF F g)) :
    b.ex (err Y) + V.ex (err Y) ≤ ε := by
  have half (μ : Law (A n)) (hμ : μ.ex (changeF F) ≤ δ) : μ.ex (err Y) ≤ ε / 2 := by
    have h := μ.ex_mono herr
    rw [Law.ex_const_mul, Law.ex_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hμ (by positivity)) (by positivity)).trans hp)
  exact (add_le_add (half b hb) (half V hv)).trans_eq (add_halves ε)

end Diameter250.Faster.Independent.RaiseTransport
end

/- Sharper/RaiseLift.lean -/
/-! Apply a finite capped-star estimate to the doubly clipped square. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.RaiseLift
variable {cfg : ShortTest.Settings}
open Core StarBase RaiseCore

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C : ℝ}

/-- The finite estimate used below, restricted to m labelled copies. -/
def Capped (P : Type) [Fintype P] [DecidableEq P] (C : ℝ) : Prop :=
  ∀ {m n : ℕ} [NeZero n] {F H : Arr P n} {ν : Law (A n)} {T B W D : ℝ}
    (_hn : 2 ≤ n)
    (_hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (_hL : 0 ≤ C) (_hF : ∀ z a, 0 ≤ F z a) (_hH : ∀ z a, 0 ≤ H z a)
    (_hmeanF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ C)
    (_hmeanH : ∀ a, (unif (Input P n)).ex (fun z => H z a) ≤ C)
    (_hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ C)
    (_hline : ∀ z p a, (unif (Fin n)).ex (fun x => F (Function.update z p x) a) ≤ C)
    (_hcut : ∀ z a, 0 < F z a → T ≤ H z a) (_hT : 0 < T)
    (_hmax : ∀ z a, F z a ≤ W)
    (_hW : W ^ (m - 1) ≤ B ^ (m - 1) * n) (_hD : 0 < D)
    (c : Fin m × P),
    ∃ X : Arr (Rest c) n, lines X D ∧
      (avgF F) ^ m - (↑(m * Fintype.card P) : ℝ) *
        (C * (C ^ (m - 1 - 1) * ((m - 1 : ℕ) : ℝ) *
          ν.ex (changeF F)) +
          C ^ 2 * ((4 * C ^ 2) ^ (m - 1) + (C * B) ^ (m - 1)) / D)
        ≤ mass X ∧
      centre X ≤ D * ((n : ℝ) * (C / T) ^ m) ∧
      ∀ g : A n, err X g ≤ 2 ^ (m * Fintype.card P) *
        (C ^ (m - 1) * m * changeF F g)

theorem lift (hc : 1 ≤ C) (cap : Capped P C) : Lift cfg P C := by
  intro m M B D t ε δ hm hM hb hD ht _ _ price relabel c n nz b V X hn inp hx heavy up eb ev
  let T : ℝ := t * (n:ℝ) ^ (1 / (m:ℝ))
  let W : ℝ := B * (n:ℝ) ^ (1 / ((m - 1 : ℕ):ℝ))
  let H : Arr P n := fun z a => (n:ℝ) * X z a ^ 2
  let F : Arr P n := fun z a => min (max 0 (H z a - T)) W
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hT : 0 < T := mul_pos ht (Real.rpow_pos_of_pos hn' _)
  have hW : 0 < W := mul_pos hb (Real.rpow_pos_of_pos hn' _)
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hmass : M / 2 ≤ avgF F := RaiseMass.selected hT heavy up
  have hbf : b.ex (changeF F) ≤ δ :=
    (RaiseChange.change (T := T) (W := W) hx b).trans eb
  have hvf : V.ex (changeF F) ≤ δ :=
    (RaiseChange.change (T := T) (W := W) hx V).trans ev
  obtain ⟨hf, hh, hmf, hmh, hrow, hline, hcut, hmax⟩ := RaiseBounds.bounds hx hT hW
  obtain ⟨Y, hy, hym, hyc, hye⟩ :=
    cap (F := F) (H := H) (ν := V) (B := B) (m := m) (by omega)
      (RaiseBridge.upper hn inp) hc' hf hh hmf hmh hrow hline hcut hT hmax
      (RaiseScale.top hm B) (zero_lt_one.trans_le hD) c
  refine ⟨Y, hy, ?_, hyc, RaiseTransport.transport hc' relabel hbf hvf hye⟩
  have hcost : (↑(m * Fintype.card P) : ℝ) *
      (C * (C ^ (m - 1 - 1) * ((m - 1 : ℕ) : ℝ) * V.ex (changeF F)) +
       C ^ 2 * ((4 * C ^ 2) ^ (m - 1) + (C * B) ^ (m - 1)) / D)
        ≤ (M / 2) ^ m / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvf (by positivity)) hc')
      le_rfl) (by positivity)) price
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ M / 2) hmass m
  exact le_trans (by linarith only [hpow, hcost]) hym

end Diameter250.Faster.Independent.RaiseLift
end

/- Sharper/CapBase.lean -/
/-! Coordinatewise radial scaling and the conversion from uniform measure
on all coordinates to counting measure on the chosen output. -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.CapBase
open Core

def shrink (D t : ℝ) := if t ≤ D then 1 else D / t

theorem shrink_nonneg {D t : ℝ} (hD : 0 < D) : 0 ≤ shrink D t := by
  unfold shrink
  split
  · exact zero_le_one
  · rename_i h
    exact div_nonneg hD.le (hD.trans (lt_of_not_ge h)).le

theorem shrink_le {D t : ℝ} (hD : 0 < D) : shrink D t ≤ 1 := by
  unfold shrink
  split
  · exact le_rfl
  · rename_i h
    exact (div_le_one (hD.trans (lt_of_not_ge h))).mpr (lt_of_not_ge h).le

theorem shrink_mul {D t : ℝ} (hD : 0 < D) : shrink D t * t = min t D := by
  unfold shrink
  split
  · rename_i h
    rw [one_mul, min_eq_left h]
  · rename_i h
    rw [min_eq_right (lt_of_not_ge h).le, div_mul_cancel₀ _ (hD.trans (lt_of_not_ge h)).ne']

variable {P : Type} [DecidableEq P] {n : ℕ} [NeZero n]

def line (J : Input P n → ℝ) (d : P) (z : Input P n) : ℝ :=
  (unif (Fin n)).ex fun x => J (Function.update z d x)

def clip (D : ℝ) (J : Input P n → ℝ) (d : P) (z : Input P n) : ℝ :=
  shrink D (line J d z) * J z

def output (c : P) (J : Input P n → ℝ) : Arr (Rest c) n :=
  fun z i => Real.sqrt (J (fill c i z) / n)

theorem line_update (J : Input P n → ℝ) (d : P) (z : Input P n) (x : Fin n) :
    line J d (Function.update z d x) = line J d z := by
  simp only [line, Function.update_idem]

theorem clip_line (D : ℝ) (J : Input P n → ℝ) (d : P) (z : Input P n) :
    line (clip D J d) d z = shrink D (line J d z) * line J d z := by
  change (unif (Fin n)).ex (fun x => shrink D (line J d (Function.update z d x)) *
    J (Function.update z d x)) = _
  simp only [line_update, Law.ex_const_mul]
  rfl

end Diameter250.Faster.Independent.CapBase
end

/- Sharper/CapClip.lean -/
namespace Diameter250.Faster.Independent.CapClip
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.CapBase

/-- Clipping at one coordinate costs precisely the mean excess of its line averages. -/
theorem clip_bounds {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    {D : ℝ} (hD : 0 < D) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z) (d : P) :
    (∀ z, 0 ≤ clip D J d z) ∧
    (∀ z, clip D J d z ≤ J z) ∧
    (∀ z, line (clip D J d) d z ≤ D) ∧
    (unif (Input P n)).ex J = (unif (Input P n)).ex (clip D J d) +
      (unif (Input P n)).ex (fun z => max 0 (line J d z - D)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    unfold clip
    exact mul_nonneg (shrink_nonneg hD) (hJ z)
  · intro z
    unfold clip
    exact mul_le_of_le_one_left (hJ z) (shrink_le hD)
  · intro z
    rw [clip_line, shrink_mul hD]
    exact min_le_right _ _
  rw [← JoinBounds.ex_update d J, ← JoinBounds.ex_update d (clip D J d), ← Law.ex_add]
  apply Law.ex_congr
  intro z
  change line J d z = line (clip D J d) d z + max 0 (line J d z - D)
  rw [clip_line, shrink_mul hD]
  rcases le_total (line J d z) D with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring

end Diameter250.Faster.Independent.CapClip

/- Sharper/CapScalar.lean -/
namespace Diameter250.Faster.Independent.CapScalar

open CapBase

private lemma shrink_antitone {D x y : ℝ} (hD : 0 < D) (hxy : x ≤ y) :
    shrink D y ≤ shrink D x := by
  by_cases hx : x ≤ D
  · rw [show shrink D x = 1 by rw [shrink, if_pos hx]]
    exact shrink_le hD
  have hDx : D < x := lt_of_not_ge hx
  rw [shrink, if_neg (not_le.mpr (hDx.trans_le hxy)), shrink, if_neg hx]
  exact div_le_div_of_nonneg_left hD.le (hD.trans hDx) hxy

/-- First scale both lines by the smaller factor. The correction on the
line of smaller mean costs at most the difference of the two means. -/
private lemma lip_of_le {T : Type} (μ : Law T) {D : ℝ} (hD : 0 < D)
    {u v : T → ℝ} (hv : ∀ x, 0 ≤ v x) (hvu : μ.ex v ≤ μ.ex u) :
    μ.ex (fun x => |shrink D (μ.ex u) * u x - shrink D (μ.ex v) * v x|) ≤
      2 * μ.ex (fun x => |u x - v x|) := by
  let a := shrink D (μ.ex u)
  let b := shrink D (μ.ex v)
  have h0 : 0 ≤ a := shrink_nonneg hD
  have h1 : a ≤ 1 := shrink_le hD
  have hab : a ≤ b := shrink_antitone hD hvu
  have hm : b * μ.ex v ≤ a * μ.ex u := by
    dsimp only [a, b]
    rw [shrink_mul hD, shrink_mul hD]
    exact min_le_min_right _ hvu
  have hc : (b - a) * μ.ex v ≤ μ.ex (fun x => |u x - v x|) := by
    calc
      _ ≤ a * (μ.ex u - μ.ex v) := by
        rw [sub_mul, mul_sub]
        exact sub_le_sub hm le_rfl
      _ ≤ μ.ex u - μ.ex v := mul_le_of_le_one_left (sub_nonneg.mpr hvu) h1
      _ ≤ _ := by
        rw [← Law.ex_sub]
        exact μ.ex_mono fun x => le_abs_self _
  calc
    _ ≤ μ.ex (fun x => |u x - v x| + (b - a) * v x) := by
      apply μ.ex_mono
      intro x
      refine (abs_sub_le (a * u x) (a * v x) (b * v x)).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg h0, abs_sub_comm (a * v x) (b * v x),
        ← sub_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hab) (hv x))]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h1) le_rfl
    _ ≤ _ := by
      rw [Law.ex_add, Law.ex_const_mul, two_mul]
      exact add_le_add le_rfl hc

/-- Capping a nonnegative line at mean D is 2-Lipschitz in L¹. -/
theorem lip {T : Type} (μ : Law T) {D : ℝ} (hD : 0 < D)
    {u v : T → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    μ.ex (fun x => |shrink D (μ.ex u) * u x - shrink D (μ.ex v) * v x|) ≤
      2 * μ.ex (fun x => |u x - v x|) := by
  rcases le_total (μ.ex v) (μ.ex u) with h | h
  · exact lip_of_le μ hD hv h
  · simpa only [abs_sub_comm] using lip_of_le μ hD hu h


end Diameter250.Faster.Independent.CapScalar

/- Sharper/CapMove.lean -/
/-! A common permutation of the letters commutes with clipping a coordinate. -/
noncomputable section
open Babai.Alt
namespace Diameter250.Faster.Independent.CapMove
open Core CapBase

theorem line_move {P : Type} [DecidableEq P] {n : ℕ} [NeZero n]
    (J : Input P n → ℝ) (d : P) (g : A n) (z : Input P n) :
    line J d (move g z) = line (fun w => J (move g w)) d z := by
  unfold line
  refine (ex_unif_equiv g.val (fun x => J (Function.update (move g z) d x))).symm.trans ?_
  apply Law.ex_congr
  intro x
  apply congrArg J
  funext i
  by_cases h : i = d <;> simp [move, h]

theorem clip_move {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    (D : ℝ) (J : Input P n → ℝ) (d : P) (g : A n) (z : Input P n) :
    clip D J d (move g z) = clip D (fun w => J (move g w)) d z := by
  unfold clip
  rw [line_move]

end Diameter250.Faster.Independent.CapMove
end

/- Sharper/CapLip.lean -/
namespace Diameter250.Faster.Independent.CapLip
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.CapBase
open Babai.Alt

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]

/-- Average the line estimate by resampling the clipped coordinate. -/
theorem clip_lipschitz {D : ℝ} (hD : 0 < D) {J K : Input P n → ℝ}
    (hJ : ∀ z, 0 ≤ J z) (hK : ∀ z, 0 ≤ K z) (d : P) :
    (unif (Input P n)).ex (fun z => |clip D J d z - clip D K d z|) ≤
      2 * (unif (Input P n)).ex (fun z => |J z - K z|) := by
  rw [← JoinBounds.ex_update d (fun z => |clip D J d z - clip D K d z|),
      ← JoinBounds.ex_update d (fun z => |J z - K z|), ← Law.ex_const_mul]
  apply Law.ex_mono
  intro z
  simp only [clip, line_update]
  exact CapScalar.lip (unif (Fin n)) hD
    (u := fun x => J (Function.update z d x))
    (v := fun x => K (Function.update z d x))
    (fun _ => hJ _) (fun _ => hK _)

/-- A single line clipping multiplies the variation under relabelling by at most two. -/
theorem clip_variation {D : ℝ} (hD : 0 < D) {J : Input P n → ℝ}
    (hJ : ∀ z, 0 ≤ J z) (d : P) (g : A n) :
    (unif (Input P n)).ex (fun z => |clip D J d z - clip D J d (move g z)|) ≤
      2 * (unif (Input P n)).ex (fun z => |J z - J (move g z)|) := by
  simpa only [CapMove.clip_move] using
    clip_lipschitz hD hJ (K := fun z => J (move g z)) (fun _ => hJ _) d


end Diameter250.Faster.Independent.CapLip

/- Sharper/CapAll.lean -/
/-! Successive line caps. No commutativity between different caps is needed.
Each new cap decreases the array pointwise, so its cost is bounded by the
corresponding excess in the original array. -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.CapAll
open Core CapBase

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
  {D E : ℝ} {J : Input P n → ℝ}

theorem cap_on (hD : 0 < D) (hJ : ∀ z, 0 ≤ J z)
    (hE : ∀ d, (unif (Input P n)).ex (fun z => max 0 (line J d z - D)) ≤ E)
    (s : Finset P) :
    ∃ K : Input P n → ℝ, (∀ z, 0 ≤ K z) ∧ (∀ z, K z ≤ J z) ∧
      (∀ d ∈ s, ∀ z, line K d z ≤ D) ∧
      (unif (Input P n)).ex J - (s.card : ℝ) * E ≤ (unif (Input P n)).ex K ∧
      ∀ g : A n, (unif (Input P n)).ex (fun z => |K z - K (move g z)|) ≤
        2 ^ s.card * (unif (Input P n)).ex (fun z => |J z - J (move g z)|) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨J, hJ, fun _ => le_rfl, by simp, by simp, by simp⟩
  | @insert d s hd ih =>
    obtain ⟨K,hK,hKJ,hL,hM,hV⟩ := ih
    obtain ⟨hp,hk,hl,hm⟩ := CapClip.clip_bounds hD hK d
    refine ⟨clip D K d, hp, fun z => (hk z).trans (hKJ z), ?_, ?_, ?_⟩
    · intro e he z
      rcases mem_insert.mp he with rfl | he
      · exact hl z
      · exact (Law.ex_mono (unif (Fin n)) fun x => hk (Function.update z e x)).trans (hL e he z)
    · have hcost : (unif (Input P n)).ex (fun z => max 0 (line K d z - D)) ≤ E := by
        refine le_trans ?_ (hE d)
        apply Law.ex_mono
        intro z
        exact max_le_max le_rfl (sub_le_sub
          (Law.ex_mono (unif (Fin n)) fun x => hKJ (Function.update z d x)) le_rfl)
      rw [card_insert_of_notMem hd, Nat.cast_add, Nat.cast_one]
      linarith only [hm, hM, hcost]
    · intro g
      rw [card_insert_of_notMem hd, pow_succ', mul_assoc]
      exact (CapLip.clip_variation hD hK d g).trans
        (mul_le_mul_of_nonneg_left (hV g) (by norm_num))

theorem cap_all (hD : 0 < D) (hJ : ∀ z, 0 ≤ J z)
    (hE : ∀ d, (unif (Input P n)).ex (fun z => max 0 (line J d z - D)) ≤ E) :
    ∃ K : Input P n → ℝ, (∀ z, 0 ≤ K z) ∧ (∀ z, K z ≤ J z) ∧
      (∀ d z, line K d z ≤ D) ∧
      (unif (Input P n)).ex J - (Fintype.card P : ℝ) * E ≤ (unif (Input P n)).ex K ∧
      ∀ g : A n, (unif (Input P n)).ex (fun z => |K z - K (move g z)|) ≤
        2 ^ Fintype.card P * (unif (Input P n)).ex (fun z => |J z - J (move g z)|) := by
  obtain ⟨K,hK,hKJ,hL,hM,hV⟩ := cap_on hD hJ hE Finset.univ
  rw [card_univ] at hM hV
  exact ⟨K, hK, hKJ, fun d => hL d (mem_univ d), hM, hV⟩

end Diameter250.Faster.Independent.CapAll
end

/- Sharper/JoinMeans.lean -/
/-!
# Uniform means for joining two kernels at one letter

In the repeated-grid argument the two input blocks are drawn independently.
The shared letter is summed over in the joint kernel. The factor n in left
converts that sum to a uniform mean. Apply weight_joint with H = ker X τ.
No positivity or invariance assumption enters these identities.
-/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.JoinMeans
open Diameter250.Faster.Independent.Core

theorem ex_prod_equiv {X Y Z : Type*} [Finite X] [Finite Y] [Finite Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (e : X × Y ≃ Z) (F : Z → ℝ) :
    (unif Z).ex F = (unif X).ex fun x => (unif Y).ex fun y => F (e (x,y)) :=
  (ex_unif_equiv e F).symm.trans (ex_unif_pair _)

variable {n : ℕ} {P : Type} [Fintype P] [NeZero n] [DecidableEq P]

theorem ex_branch (c : P) (F : Input (Branch c) n → ℝ) :
    (unif (Input (Branch c) n)).ex F =
      (unif (Input P n)).ex fun x =>
        (unif (Input (Rest c) n)).ex fun y => F (Sum.elim x y) :=
  ex_prod_equiv (Equiv.sumArrowEquivProdArrow P (Rest c) (Fin n)).symm F

theorem ex_branch_comp (c : P) (F : Input P n → Input (Rest c) n → ℝ) :
    ((unif (Input (Branch c) n)).ex fun z => F (z ∘ Sum.inl) (z ∘ Sum.inr)) =
      (unif (Input P n)).ex fun x => (unif (Input (Rest c) n)).ex fun y => F x y :=
  ex_branch c (fun z => F (z ∘ Sum.inl) (z ∘ Sum.inr))

/-- Inverse of reading coordinate c and restricting to its complement. -/
def fillEquiv (c : P) : Fin n × Input (Rest c) n ≃ Input P n where
  toFun p := fill c p.1 p.2
  invFun z := (z c, fun j => z j.val)
  left_inv p := by
    apply Prod.ext
    · simp [fill]
    · funext j
      simp [fill, j.property]
  right_inv z := by
    funext j
    by_cases h : j = c <;> simp [fill, h]

theorem ex_fill (c : P) (F : Input P n → ℝ) :
    (unif (Input P n)).ex F =
      (unif (Fin n)).ex fun a =>
        (unif (Input (Rest c) n)).ex fun y => F (fill c a y) :=
  ex_prod_equiv (fillEquiv c) F

theorem ex_right (c : P) (H : Arr P n) :
    (unif (Fin n)).ex (right c H) = weight H :=
  (ex_fill c (fun z => ∑ i, H z i)).symm

omit [DecidableEq P] in
theorem ex_left_mul (H : Arr P n) (f : Fin n → ℝ) :
    ((unif (Fin n)).ex fun a => left H a * f a) =
      (unif (Input P n)).ex fun x => ∑ a, H x a * f a := by
  rw [Law.ex_sum _ univ (fun a x => H x a * f a),
    sum_eq_card_mul_ex_unif, Fintype.card_fin, ← Law.ex_const_mul]
  apply Law.ex_congr
  intro a
  rw [left, Law.ex_mul_const, mul_assoc]

omit [DecidableEq P] in
theorem ex_left (H : Arr P n) :
    (unif (Fin n)).ex (left H) = weight H := by
  simpa only [mul_one, weight] using ex_left_mul H (fun _ => 1)

/-- General product rule for the two blocks. R can be a row sum, an
error, or any other scalar test depending on the second block and a. -/
theorem ex_branch_pair (c : P) (H : Arr P n) (R : Fin n → Input (Rest c) n → ℝ) :
    ((unif (Input (Branch c) n)).ex fun z =>
        ∑ a, H (z ∘ Sum.inl) a * R a (z ∘ Sum.inr)) =
      (unif (Fin n)).ex fun a => left H a * (unif (Input (Rest c) n)).ex (R a) := by
  rw [ex_left_mul, ex_branch c]
  apply Law.ex_congr
  intro x
  change ((unif (Input (Rest c) n)).ex fun y => ∑ a, H x a * R a y) = _
  rw [Law.ex_sum _ univ (fun a y => H x a * R a y)]
  exact sum_congr rfl fun a _ => Law.ex_const_mul _ _ _

theorem weight_joint (c : P) (H : Arr P n) :
    weight (joint c H) =
      (unif (Fin n)).ex fun a => left H a * right c H a := by
  refine Eq.trans ?_ (ex_branch_pair c H (fun a y => ∑ i, H (fill c a y) i))
  unfold weight
  apply Law.ex_congr
  intro z
  simp only [joint, Finset.mul_sum]
  rw [Finset.sum_comm]


end Diameter250.Faster.Independent.JoinMeans
end

/- Sharper/CapMass.lean -/
/-! Putting one input in the output slot preserves the mean as mass and
preserves the proportion of positive entries. -/
namespace Diameter250.Faster.Independent.CapMass
open Core CapBase Finset

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]

private theorem ex_rest_fill (c : P) (F : Input P n → ℝ) :
    (unif (Input (Rest c) n)).ex (fun z =>
      (unif (Fin n)).ex (fun i => F (fill c i z))) = (unif (Input P n)).ex F :=
  (Law.ex_comm (unif (Input (Rest c) n)) (unif (Fin n))
    (fun z i => F (fill c i z))).trans (JoinMeans.ex_fill c F).symm

theorem mass_output (c : P) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z) :
    mass (output c J) = (unif (Input P n)).ex J := by
  rw [mass, ← ex_rest_fill c J]
  apply Law.ex_congr
  intro z
  rw [ex_unif, Fintype.card_fin, sum_div]
  exact sum_congr rfl fun i _ =>
    Real.sq_sqrt (div_nonneg (hJ (fill c i z)) (Nat.cast_nonneg n))

theorem support_output (c : P) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z) :
    (unif (Input (Rest c) n)).ex (fun z =>
      (unif (Fin n)).ex (fun i => if 0 < output c J z i then (1 : ℝ) else 0)) =
    (unif (Input P n)).ex (fun z => if 0 < J z then (1 : ℝ) else 0) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [← ex_rest_fill c (fun z => if 0 < J z then (1 : ℝ) else 0)]
  apply Law.ex_congr
  intro z
  apply Law.ex_congr
  intro i
  rcases (hJ (fill c i z)).eq_or_lt with hz | hz
  · simp [output, ← hz]
  · have ho : 0 < output c J z i := Real.sqrt_pos_of_pos (div_pos hz hn)
    rw [if_pos ho, if_pos hz]

end Diameter250.Faster.Independent.CapMass

/- Sharper/JoinedLines.lean -/
/-!
## Line bounds under composition in Section 5

Use c for the input position of the second array occupied by the first
array's output. The free coordinates are the final output, every input in
the first copy (including c), and every input of the second copy except c.
For each line, sum over its free letter before summing over the joining
letter. For a free letter in the first copy the last sum then uses the
input bound at c of the second copy. This is why output bounds alone
would be insufficient. The bound is A² with counting measure on lines.
-/

noncomputable section
open Finset
namespace Diameter250.Faster.Independent.JoinedLines
open Diameter250.Faster.Independent.Core

variable {n : ℕ} {P : Type} [DecidableEq P] {A τ : ℝ} {X : Arr P n}

/-- The only estimate in the line calculation. The two factors may have
different bounds, and the free variable need not have the joining type. -/
lemma sum_product {I J : Type} [Fintype I] [Fintype J] {B : ℝ}
    (u : I → ℝ) (v : I → J → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hu' : (∑ i, u i) ≤ A) (hv : ∀ i, (∑ j, v i j) ≤ B) (hb : 0 ≤ B) :
    (∑ j, ∑ i, u i * v i j) ≤ A * B := by
  rw [sum_comm]
  calc
    _ ≤ ∑ i, u i * B := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hv i) (hu i)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hu' hb

lemma fill_update (c : P) (a b : Fin n) (y : Input (Rest c) n) :
    fill c a y = Function.update (fill c b y) c a := by
  funext i
  by_cases hi : i = c <;> simp [fill, Function.update_apply, hi]

lemma inl_change (c b : P) (z : Input (Branch c) n) (x : Fin n) :
    Function.update z (Sum.inl b) x ∘ Sum.inl =
      Function.update (z ∘ Sum.inl) b x := by
  funext i
  simp [Function.update_apply]

lemma inr_fixed (c b : P) (z : Input (Branch c) n) (x : Fin n) :
    Function.update z (Sum.inl b) x ∘ Sum.inr = z ∘ Sum.inr := by
  funext i
  simp [Function.update_apply]

lemma inl_fixed (c : P) (b : Rest c) (z : Input (Branch c) n) (x : Fin n) :
    Function.update z (Sum.inr b) x ∘ Sum.inl = z ∘ Sum.inl := by
  funext i
  simp [Function.update_apply]

lemma inr_change (c : P) (b : Rest c) (z : Input (Branch c) n) (a x : Fin n) :
    fill c a (Function.update z (Sum.inr b) x ∘ Sum.inr) =
      Function.update (fill c a (z ∘ Sum.inr)) b.val x := by
  funext i
  by_cases hi : i = c
  · subst i
    simp [fill, Function.update_apply, Ne.symm b.property]
  have eq : (⟨i,hi⟩ : Rest c) = b ↔ i = b.val := Subtype.ext_iff
  simp [fill, Function.update_apply, hi, eq]

/-- Nonnegative entries with bounded sums on all lines are closed under
joining, with the bound squared. -/
theorem joint_lines (c : P) (H : Arr P n)
    (hn : ∀ z i, 0 ≤ H z i)
    (ho : ∀ z, (∑ i, H z i) ≤ A)
    (hi : ∀ z b i, (∑ x, H (Function.update z b x) i) ≤ A)
    (hA : 0 ≤ A) :
    (∀ z, (∑ i, joint c H z i) ≤ A^2) ∧
    (∀ z b i, (∑ x, joint c H (Function.update z b x) i) ≤ A^2) := by
  rw [sq]
  constructor
  · intro z
    exact sum_product (H (z ∘ Sum.inl)) (fun a => H (fill c a (z ∘ Sum.inr)))
      (hn _) (ho _) (fun _ => ho _) hA
  intro z b i
  cases b with
  | inl b =>
    have hc : (∑ a, H (fill c a (z ∘ Sum.inr)) i) ≤ A := by
      apply le_trans _ (hi (fill c i (z ∘ Sum.inr)) c i)
      exact sum_le_sum fun a _ => by rw [fill_update c a i]
    simp only [joint, inl_change, inr_fixed]
    have h := sum_product (fun a => H (fill c a (z ∘ Sum.inr)) i)
      (fun a x => H (Function.update (z ∘ Sum.inl) b x) a)
      (fun _ => hn _ _) hc (fun a => hi _ b a) hA
    simpa only [mul_comm] using h
  | inr b =>
    simp only [joint, inl_fixed, inr_change]
    exact sum_product (H (z ∘ Sum.inl))
      (fun a x => H (Function.update (fill c a (z ∘ Sum.inr)) b.val x) i)
      (hn _) (ho _) (fun a => hi _ b.val i) hA

lemma more_sq (c : P) (X : Arr P n) (τ : ℝ) (z : Input (Branch c) n) (i : Fin n) :
    more c X τ z i ^ 2 = joint c (ker X τ) z i := by
  apply Real.sq_sqrt
  exact sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)

/-- The same bound holds for zero threshold. -/
theorem lines_more_nonneg (c : P) (hX : lines X A) (hτ : 0 ≤ τ) (hA : 0 ≤ A) :
    lines (more c X τ) (A^2) := by
  have hk (z : Input P n) (i : Fin n) : ker X τ z i ≤ X z i ^ 2 :=
    max_le (sq_nonneg _) (sub_le_self _ hτ)
  simp only [lines, more_sq]
  exact joint_lines c (ker X τ) (fun _ _ => le_max_left _ _)
    (fun z => (sum_le_sum fun i _ => hk z i).trans (hX.1 z))
    (fun z b i => (sum_le_sum fun a _ => hk (Function.update z b a) i).trans (hX.2 z b i))
    hA

theorem lines_more (c : P) (hX : lines X A) (hτ : 0 < τ) (hA : 0 ≤ A) :
    lines (more c X τ) (A^2) :=
  lines_more_nonneg c hX hτ.le hA

theorem more_sq_le (c : P) (hX : lines X A) (hτ : 0 < τ) (hA : 0 ≤ A) :
    ∀ z i, more c X τ z i ^ 2 ≤ A^2 := by
  intro z i
  exact (single_le_sum (f := fun j => more c X τ z j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans ((lines_more c hX hτ hA).1 z)


end Diameter250.Faster.Independent.JoinedLines
end

/- Sharper/CapLines.lean -/
namespace Diameter250.Faster.Independent.CapLines
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.CapBase

private lemma fill_rest_update {P : Type} [DecidableEq P] {n : ℕ}
    (c : P) (d : Rest c) (z : Input (Rest c) n) (i x : Fin n) :
    fill c i (Function.update z d x) = Function.update (fill c i z) d.val x := by
  funext j
  by_cases hj : j = c
  · subst j
    simp [fill, Ne.symm d.property]
  have he : (⟨j,hj⟩ : Rest c) = d ↔ j = d.val := Subtype.ext_iff
  simp [fill, Function.update_apply, hj, he]

/-- Choosing c as the output turns the uniform mean on each coordinate line
of J into the sum of squares on the corresponding line of the array. -/
theorem lines_output {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    {D : ℝ} (c : P) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z)
    (h : ∀ (d : P) z, line J d z ≤ D) : lines (output c J) D := by
  have sq_output (z : Input (Rest c) n) (i : Fin n) :
      output c J z i ^ 2 = J (fill c i z) / (n : ℝ) :=
    Real.sq_sqrt (div_nonneg (hJ _) (Nat.cast_nonneg _))
  simp only [lines, sq_output]
  constructor
  · intro z
    simpa only [line, ex_unif, Fintype.card_fin, Finset.sum_div,
      ← JoinedLines.fill_update] using h c (fill c 0 z)
  · intro z d i
    simpa only [line, ex_unif, Fintype.card_fin, Finset.sum_div,
      fill_rest_update] using h d.val (fill c i z)

end Diameter250.Faster.Independent.CapLines

/- Sharper/CapCentre.lean -/
namespace Diameter250.Faster.Independent.CapCentre
open Finset Diameter250.Faster.Independent.Core

/-- The constant projection is bounded by the row energy cap times the
average support fraction. Only the output line of the cap is used. -/
theorem centre_support {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    {D : ℝ} {X : Arr P n} (hX : ∀ z i, 0 ≤ X z i) (h : lines X D) :
    centre X ≤ D * (unif (Input P n)).ex
      (fun z => (unif (Fin n)).ex (fun i => if 0 < X z i then (1 : ℝ) else 0)) := by
  rw [centre, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun z => ?_
  rw [ex_unif, Fintype.card_fin, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  let b : Fin n → ℝ := fun i => if 0 < X z i then 1 else 0
  have hb (i : Fin n) : b i ^ 2 = b i := by
    by_cases hi : 0 < X z i <;> simp [b, hi]
  have hx (i : Fin n) : X z i * b i = X z i := by
    by_cases hi : 0 < X z i
    · simp [b, hi]
    · rw [le_antisymm (le_of_not_gt hi) (hX z i), zero_mul]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (X z) b
  have hn : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have bound := cs.trans (mul_le_mul_of_nonneg_right (h.1 z) hn)
  simp only [hx, hb] at bound
  exact bound


end Diameter250.Faster.Independent.CapCentre

/- Sharper/CapErr.lean -/
namespace Diameter250.Faster.Independent.CapErr
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.CapBase
open Real Finset

private lemma sqrt_diff_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (√u - √v)^2 ≤ |u - v| := by
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have t := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg u)
    linarith only [t, sq_sqrt hu, sq_sqrt hv]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have t := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg v)
  linarith only [t, sq_sqrt hu, sq_sqrt hv]

/-- Counting the outputs of the normalised square root and averaging the
remaining inputs costs at most the mean absolute change of J. -/
theorem err_output {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    (c : P) {J : Input P n → ℝ} (hJ : ∀ z, 0 ≤ J z) (g : Babai.Alt.A n) :
    err (output c J) g ≤ (unif (Input P n)).ex (fun z => |J z - J (move g z)|) := by
  have hf (i : Fin n) (y : Input (Rest c) n) :
      fill c (g.val i) (move g y) = move g (fill c i y) := by
    funext j
    by_cases h : j = c <;> simp [move, fill, h]
  let F : Input P n → ℝ := fun z => |J z - J (move g z)|
  have havg : (unif (Input P n)).ex F =
      (unif (Input (Rest c) n)).ex (fun y => ∑ i : Fin n, F (fill c i y) / (n : ℝ)) := by
    rw [JoinMeans.ex_fill c F, Law.ex_comm _ _ (fun i y => F (fill c i y))]
    apply Law.ex_congr
    intro y
    rw [ex_unif, Fintype.card_fin, sum_div]
  refine le_trans ?_ havg.symm.le
  unfold err Core.dist shift output
  refine Law.ex_mono _ fun y => sum_le_sum fun i _ => ?_
  rw [hf]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply (sqrt_diff_sq (div_nonneg (hJ (fill c i y)) hn)
    (div_nonneg (hJ (move g (fill c i y))) hn)).trans_eq
  simp only [F, ← sub_div, abs_div, abs_of_nonneg hn]

end Diameter250.Faster.Independent.CapErr

/- Sharper/StarProd.lean -/
/-! Product expectations on the independent copies in the star construction. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.StarProd
variable {I Z : Type*}

theorem iid_prod [Fintype I] (μ : Law Z) (f : I → Z → ℝ) :
    ((μ.iid I).ex fun x => ∏ i, f i (x i)) = ∏ i, μ.ex (f i) :=
  Law.ex_pi_prod (fun _ : I => μ) f

theorem iid_prod_finset [Finite I] (μ : Law Z) (S : Finset I) (f : I → Z → ℝ) :
    ((μ.iid I).ex fun x => ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, μ.ex (f i) :=
  Law.ex_pi_prod_finset (fun _ : I => μ) S f

theorem iid_pow (I : Type*) [Fintype I] (μ : Law Z) (f : Z → ℝ) :
    ((μ.iid I).ex fun x => ∏ i, f (x i)) = μ.ex f ^ Fintype.card I := by
  simpa only [prod_const, card_univ] using iid_prod μ (fun _ : I => f)

variable [Finite Z] [Nonempty Z]

theorem unif_prod [Fintype I] (f : I → Z → ℝ) :
    ((unif (I → Z)).ex fun x => ∏ i, f i (x i)) = ∏ i, (unif Z).ex (f i) := by
  rw [unif_fun I Z, iid_prod]

theorem unif_prod_finset [Finite I] (S : Finset I) (f : I → Z → ℝ) :
    ((unif (I → Z)).ex fun x => ∏ i ∈ S, f i (x i)) = ∏ i ∈ S, (unif Z).ex (f i) := by
  rw [unif_fun I Z, iid_prod_finset]

theorem unif_pow (I : Type*) [Fintype I] (f : Z → ℝ) :
    ((unif (I → Z)).ex fun x => ∏ i, f (x i)) = (unif Z).ex f ^ Fintype.card I := by
  rw [unif_fun I Z, iid_pow]

end Diameter250.Faster.Independent.StarProd
end

/- Sharper/StarMass.lean -/
/-! Uniform mass of a product of independent inputs sharing one output. -/
noncomputable section
namespace Diameter250.Faster.Independent.StarMass
open Diameter250.Faster.Independent.Core StarBase

/-- The power mean inequality for a finitely supported law. -/
theorem ex_pow_le {Ω : Type*} (μ : Law Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) (m : ℕ) :
    μ.ex f ^ m ≤ μ.ex (fun x => f x ^ m) := by
  rw [μ.ex_eq_sum_support, μ.ex_eq_sum_support]
  exact Real.pow_arith_mean_le_arith_mean_pow μ.support μ.mass f
    (fun x _ => μ.mass_nonneg x) μ.sum_support_mass (fun x _ => hf x) m

variable {P : Type} {n : ℕ} [NeZero n] (I : Type) [Fintype I]

theorem J_nonneg {F : Arr P n} (hF : ∀ z a, 0 ≤ F z a) (x : I → Input P n) :
    0 ≤ J I F x :=
  (unif (Fin n)).ex_nonneg (fun a => ∏ i, F (x i) a)
    fun a => Finset.prod_nonneg fun i _ => hF (x i) a

variable [Fintype P]

/-- Averaging the inputs first leaves the power of the column mean. -/
theorem J_exact (F : Arr P n) :
    (unif (I → Input P n)).ex (J I F) =
      (unif (Fin n)).ex (fun a => ((unif (Input P n)).ex fun z => F z a) ^ Fintype.card I) := by
  calc
    _ = (unif (Fin n)).ex (fun a =>
        (unif (I → Input P n)).ex fun x => ∏ i, F (x i) a) :=
      Law.ex_comm _ _ (fun (x : I → Input P n) a => ∏ i, F (x i) a)
    _ = _ := Law.ex_congr _ fun a => StarProd.unif_pow I (fun z => F z a)

theorem J_mass {F : Arr P n} (hF : ∀ z a, 0 ≤ F z a) :
    avgF F ^ Fintype.card I ≤ (unif (I → Input P n)).ex (J I F) := by
  rw [J_exact, avgF, Law.ex_comm _ _ F]
  exact ex_pow_le _ (fun a => (unif (Input P n)).ex fun z => F z a)
    (fun a => Law.ex_nonneg _ _ fun z => hF z a) _


end Diameter250.Faster.Independent.StarMass
end

/- Sharper/StarSparse.lean -/
/-!
A positive star has a common output in the support of every factor.
For each output, independence raises the one-block probability to
the number of blocks. The union bound costs only the number of outputs.
-/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.StarSparse
open Core StarBase

variable {P : Type} {n : ℕ} [NeZero n]
  (I : Type) [Fintype I] {F H : Arr P n} {A T : ℝ}

theorem common_output (hF : ∀ z a, 0 ≤ F z a)
    (w : I → Input P n) (hw : 0 < J I F w) :
    ∃ a, ∀ i, 0 < F (w i) a := by
  obtain ⟨a, ha⟩ := (unif (Fin n)).exists_ex_le (fun a => ∏ i, F (w i) a)
  have hp : 0 < ∏ i, F (w i) a := hw.trans_le ha
  refine ⟨a, fun i => lt_of_le_of_ne (hF (w i) a) ?_⟩
  intro h
  exact hp.ne' (prod_eq_zero (f := fun j => F (w j) a) (mem_univ i) h.symm)

variable [Fintype P]

/-- Keep the actual support probabilities when they vary with the output. -/
theorem support_bound (hF : ∀ z a, 0 ≤ F z a) :
    (unif (I → Input P n)).pr (fun w => 0 < J I F w) ≤
      ∑ a, ((unif (Input P n)).pr (fun z => 0 < F z a)) ^ Fintype.card I := by
  let E (a : Fin n) (w : I → Input P n) := ∀ i, 0 < F (w i) a
  refine ((unif (I → Input P n)).pr_mono (common_output I hF)).trans ?_
  refine ((unif (I → Input P n)).pr_exists_le E).trans_eq ?_
  exact sum_congr rfl fun a _ => pr_unif_forall (ι := I) (fun z => 0 < F z a)

/-- Markov's inequality is applied before taking the independent copies. -/
theorem sparse (hF : ∀ z a, 0 ≤ F z a) (hH : ∀ z a, 0 ≤ H z a)
    (hmean : ∀ a, (unif (Input P n)).ex (fun z => H z a) ≤ A)
    (hcut : ∀ z a, 0 < F z a → T ≤ H z a) (hT : 0 < T) :
    (unif (I → Input P n)).ex (fun w => if 0 < J I F w then (1 : ℝ) else 0) ≤
      (n : ℝ) * (A / T) ^ Fintype.card I := by
  rw [Law.ex_ite _ (fun w => 0 < J I F w) 1 0, mul_one, mul_zero, add_zero]
  refine (support_bound I hF).trans ?_
  calc
    _ ≤ ∑ _a : Fin n, (A / T) ^ Fintype.card I := by
      apply sum_le_sum
      intro a _
      refine pow_le_pow_left₀ (Law.pr_nonneg _ _) ?_ _
      refine ((unif (Input P n)).pr_mono (fun z => hcut z a)).trans ?_
      refine ((unif (Input P n)).pr_ge_le (φ := fun z => H z a)
        (fun z => hH z a) hT).trans ?_
      exact div_le_div_of_nonneg_right (hmean a) hT.le
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Diameter250.Faster.Independent.StarSparse
end

/- Sharper/StarLines.lean -/
/-! Line means for the common-output product. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.StarLines
open Core StarBase

variable {I P : Type} {n : ℕ} [NeZero n] [Fintype I]

/-- Regrouping the independent letters into blocks preserves every mean. -/
theorem ex_curry [Fintype P] (f : (I → Input P n) → ℝ) :
    ((unif (Input (I × P) n)).ex fun w => f (Function.curry w)) =
      (unif (I → Input P n)).ex f :=
  ex_unif_equiv (Equiv.curry I P (Fin n)) f

/-- Discarding a block leaves the uniform law on all other blocks. -/
theorem ex_rest [Fintype P] [DecidableEq I] (c : I) (f : (Rest c → Input P n) → ℝ) :
    ((unif (I → Input P n)).ex fun w => f (fun i => w i.val)) =
      (unif (Rest c → Input P n)).ex f := by
  refine (ex_unif_equiv (Equiv.funSplitAt c (Input P n)) (fun t => f t.2)).trans ?_
  rw [ex_unif_pair]
  exact Law.ex_const (unif (Input P n)) ((unif (Rest c → Input P n)).ex f)

theorem ex_flat_rest [Fintype P] [DecidableEq I] (c : I) (f : (Rest c → Input P n) → ℝ) :
    ((unif (Input (I × P) n)).ex fun w => f (fun i => Function.curry w i.val)) =
      (unif (Rest c → Input P n)).ex f :=
  (ex_curry (fun w : I → Input P n => f (fun i => w i.val))).trans (ex_rest c f)

variable [DecidableEq I] [DecidableEq P]

omit [Fintype I] [NeZero n] in
lemma block_update (w : Input (I × P) n) (c : I) (p : P) (x : Fin n) :
    Function.curry (Function.update w (c,p) x) c =
      Function.update (Function.curry w c) p x := by
  funext j
  simp [Function.curry, Function.update_apply]

omit [Fintype I] [NeZero n] in
lemma rest_update (w : Input (I × P) n) (c : I) (p : P) (x : Fin n) (i : Rest c) :
    Function.curry (Function.update w (c,p) x) i.val = Function.curry w i.val := by
  funext j
  simp [Function.curry, i.property]

/-- The varying letter enters exactly one factor of the product. -/
theorem line_eq (F : Arr P n) (w : Input (I × P) n) (c : I) (p : P) :
    ((unif (Fin n)).ex fun x => Jflat I F (Function.update w (c,p) x)) =
      (unif (Fin n)).ex fun a =>
        ((unif (Fin n)).ex fun x => F (Function.update (Function.curry w c) p x) a) *
          ∏ i : Rest c, F (Function.curry w i.val) a := by
  unfold Jflat J
  rw [Law.ex_comm _ _ (fun x a =>
    ∏ i, F (Function.curry (Function.update w (c,p) x) i) a)]
  apply Law.ex_congr
  intro a
  rw [← Law.ex_mul_const]
  apply Law.ex_congr
  intro x
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ c, block_update]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [rest_update]

/-- A line in block c is bounded by its one-factor bound times the product
averaged over the common output after discarding that block. -/
theorem line_le {F : Arr P n} {A : ℝ} (hF : ∀ z a, 0 ≤ F z a)
    (hline : ∀ z p a, ((unif (Fin n)).ex fun x => F (Function.update z p x) a) ≤ A)
    (w : Input (I × P) n) (c : I) (p : P) :
    ((unif (Fin n)).ex fun x => Jflat I F (Function.update w (c,p) x)) ≤
      A * J (Rest c) F (fun i => Function.curry w i.val) := by
  rw [line_eq, J, ← Law.ex_const_mul]
  apply Law.ex_mono
  intro a
  exact mul_le_mul_of_nonneg_right (hline _ _ _) (prod_nonneg fun _ _ => hF _ _)


end Diameter250.Faster.Independent.StarLines
end

/- Sharper/StarMoment.lean -/
/-! Exact second moment of the independently relabelled product. -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.StarMoment
open Diameter250.Faster.Independent.Core StarBase

private lemma pair_first {X U : Type} (μ : Law X) (ν : Law U) (f : X → U → U → ℝ) :
    (μ.ex fun x => ν.ex fun a => ν.ex fun b => f x a b) =
      ν.ex fun a => ν.ex fun b => μ.ex fun x => f x a b := by
  rw [μ.ex_comm ν (fun x a => ν.ex fun b => f x a b)]
  exact ν.ex_congr fun a => μ.ex_comm ν (fun x b => f x a b)

private lemma square {U : Type} (ν : Law U) (f : U → ℝ) :
    ν.ex f ^ 2 = ν.ex fun a => ν.ex fun b => f a * f b := by
  simp only [sq, Law.ex_const_mul, Law.ex_mul_const]

variable {P : Type} [Fintype P] {n : ℕ} [NeZero n]

/-- A fixed relabelling preserves uniformity of the entire input block. -/
theorem shift_pair (F : Arr P n) (g : A n) (a b : Fin n) :
    ((unif (Input P n)).ex fun z => shift F g z a * shift F g z b) =
      Q F (g.val a) (g.val b) :=
  ex_unif_equiv (Equiv.arrowCongr (Equiv.refl P) g.val)
    (fun z => F z (g.val a) * F z (g.val b))

/-- For fixed relabellings, only the two output letters are shared. -/
theorem fixed {I : Type} [Fintype I] (F : Arr P n) (s : I → A n) :
    ((unif (I → Input P n)).ex fun z => Jshift F s z ^ 2) =
      (unif (Fin n)).ex fun a => (unif (Fin n)).ex fun b =>
        ∏ i, Q F ((s i).val a) ((s i).val b) := by
  let R (z : I → Input P n) (a b : Fin n) : ℝ :=
    ∏ i, (shift F (s i) (z i) a * shift F (s i) (z i) b)
  calc
    _ = (unif (I → Input P n)).ex (fun z =>
        (unif (Fin n)).ex fun a => (unif (Fin n)).ex fun b => R z a b) := by
      apply Law.ex_congr
      intro z
      unfold Jshift
      rw [square]
      simp only [R, prod_mul_distrib]
    _ = _ := by
      rw [pair_first _ _ R]
      refine Law.ex_congr _ fun a => Law.ex_congr _ fun b => ?_
      exact (StarProd.unif_prod (fun i z =>
        shift F (s i) z a * shift F (s i) z b)).trans
          (prod_congr rfl fun i _ => shift_pair F (s i) a b)

/-- The relabellings are independent across blocks and shared within each pair. -/
theorem second (I : Type) [Fintype I] (ν : Law (A n)) (F : Arr P n) :
    ((ν.iid I).ex fun s => (unif (I → Input P n)).ex fun z => Jshift F s z ^ 2) =
      (unif (Fin n)).ex fun a => (unif (Fin n)).ex fun b =>
        (ν.ex fun v => Q F (v.val a) (v.val b)) ^ Fintype.card I := by
  rw [Law.ex_congr (ν.iid I) (fixed F), pair_first _ _
    (fun (s : I → A n) a b => ∏ i, Q F ((s i).val a) ((s i).val b))]
  exact Law.ex_congr _ fun a => Law.ex_congr _ fun b =>
    StarProd.iid_pow I ν (fun v => Q F (v.val a) (v.val b))

end Diameter250.Faster.Independent.StarMoment
end

/- Sharper/StarMomentBound.lean -/
/-! The diagonal in the star second moment has mass exactly 1/n. -/
noncomputable section
open Babai.Alt
open Diameter250.Faster.Independent.Core
open Diameter250.Faster.Independent.StarBase
namespace Diameter250.Faster.Independent.StarMomentBound

variable {n r : ℕ} [NeZero n]

/-- A single exceptional entry in a uniform row. -/
theorem row_bound (a : Fin n) (L : Fin n → ℝ) {C D : ℝ}
    (h0 : ∀ b, 0 ≤ L b) (hc : 0 ≤ C) (hd : L a ≤ D)
    (hoff : ∀ b, a ≠ b → L b ≤ C) :
    (unif (Fin n)).ex (fun b => L b ^ r) ≤ C ^ r + D ^ r / (n : ℝ) := by
  calc
    _ ≤ (unif (Fin n)).ex (fun b => C ^ r + if b = a then D ^ r else 0) := by
      apply Law.ex_mono
      intro b
      by_cases h : b = a
      · subst b
        rw [ite_eq_left rfl]
        exact (pow_le_pow_left₀ (h0 a) hd r).trans (le_add_of_nonneg_left (pow_nonneg hc r))
      · rw [ite_eq_right h, add_zero]
        exact pow_le_pow_left₀ (h0 b) (hoff b (Ne.symm h)) r
    _ = _ := by
      rw [Law.ex_add, Law.ex_const, ex_unif]
      simp

variable {P : Type} [Fintype P]

/-- The power cap cancels the diagonal probability. No sign assumptions
on the numerical bounds are needed beyond the stated inequalities. -/
theorem bound (ν : Law (A n)) (F : Arr P n) {A B W : ℝ}
    (h0 : ∀ z a, 0 ≤ F z a)
    (hmean : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ A)
    (hmax : ∀ z a, F z a ≤ W)
    (hW : W ^ r ≤ B ^ r * n)
    (hoff : ∀ a b : Fin n, a ≠ b → ν.ex (fun g => Q F (g.val a) (g.val b)) ≤ 4 * A ^ 2) :
    (unif (Fin n)).ex (fun a => (unif (Fin n)).ex fun b =>
      (ν.ex (fun g => Q F (g.val a) (g.val b))) ^ r) ≤
        (4 * A ^ 2) ^ r + (A * B) ^ r := by
  apply Law.ex_le_const
  intro a
  have hm0 : 0 ≤ (unif (Input P n)).ex (fun z => F z a) :=
    Law.ex_nonneg _ _ fun z => h0 z a
  have hA : 0 ≤ A := hm0.trans (hmean a)
  have hw : 0 ≤ W := hm0.trans (Law.ex_le_const _ fun z => hmax z a)
  have hd (b : Fin n) : Q F b b ≤ A * W := by
    unfold Q
    calc
      _ ≤ (unif (Input P n)).ex (fun z => F z b * W) :=
        Law.ex_mono _ fun z => mul_le_mul_of_nonneg_left (hmax z b) (h0 z b)
      _ ≤ _ := by
        rw [Law.ex_mul_const]
        exact mul_le_mul_of_nonneg_right (hmean b) hw
  have hq (b : Fin n) : 0 ≤ ν.ex (fun g => Q F (g.val a) (g.val b)) :=
    ν.ex_nonneg _ fun g => (unif (Input P n)).ex_nonneg _ fun z =>
      mul_nonneg (h0 z (g.val a)) (h0 z (g.val b))
  refine (row_bound (r := r) a _ hq (by positivity : (0 : ℝ) ≤ 4 * A ^ 2)
    (ν.ex_le_const fun g => hd (g.val a)) (hoff a)).trans ?_
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n), mul_pow, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hW (pow_nonneg hA r)

end Diameter250.Faster.Independent.StarMomentBound
end

/- Sharper/StarLips.lean -/
/-! The L¹ change in a product on independent input blocks. The minimum
of the two factors at each coordinate gives a common lower product.
This allows all three products to be averaged before comparison. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.StarLips

variable {I Z : Type*}

private lemma prod_drop (S : Finset I) (x y : I → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hy : ∀ i, 0 ≤ y i) (hyx : ∀ i, y i ≤ x i) (hx : ∀ i, x i ≤ A) :
    (∏ i ∈ S, x i) - (∏ i ∈ S, y i) ≤ A ^ (S.card - 1) * ∑ i ∈ S, (x i - y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    by_cases hs : s = ∅
    · simp [hs]
    have hcard : 1 ≤ s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    have hp : (∏ i ∈ s, x i) ≤ A ^ s.card := by
      rw [← Finset.prod_const]
      exact prod_le_prod₀ (fun i _ => (hy i).trans (hyx i)) (fun i _ => hx i)
    rw [prod_insert hj, prod_insert hj, sum_insert hj, card_insert_of_notMem hj,
        Nat.add_sub_cancel]
    calc
      _ = (x j - y j) * (∏ i ∈ s, x i) +
          y j * ((∏ i ∈ s, x i) - (∏ i ∈ s, y i)) := by ring
      _ ≤ (x j - y j) * A ^ s.card +
          A * (A ^ (s.card - 1) * ∑ i ∈ s, (x i - y i)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (hyx j))) ?_
        exact (mul_le_mul_of_nonneg_left ih (hy j)).trans
          (mul_le_mul_of_nonneg_right ((hyx j).trans (hx j))
            (mul_nonneg (pow_nonneg hA _) (sum_nonneg fun i _ => sub_nonneg.mpr (hyx i))))
      _ = _ := by
        rw [← mul_assoc A, ← pow_succ', Nat.sub_add_cancel hcard]
        ring

theorem product_lipschitz_iid_finset [Finite I] (μ : Law Z) (S : Finset I)
    (f g : I → Z → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ i z, 0 ≤ f i z) (hg : ∀ i z, 0 ≤ g i z)
    (hfA : ∀ i, μ.ex (f i) ≤ A) (hgA : ∀ i, μ.ex (g i) ≤ A) :
    (μ.iid I).ex (fun w => |(∏ i ∈ S, f i (w i)) - (∏ i ∈ S, g i (w i))|) ≤
      A ^ (S.card - 1) * ∑ i ∈ S, μ.ex (fun z => |f i z - g i z|) := by
  let m : I → Z → ℝ := fun i z => min (f i z) (g i z)
  have hm (i : I) (z : Z) : 0 ≤ m i z := le_min (hf i z) (hg i z)
  have mf (i : I) (z : Z) : m i z ≤ f i z := min_le_left _ _
  have mg (i : I) (z : Z) : m i z ≤ g i z := min_le_right _ _
  have hm0 (i : I) : 0 ≤ μ.ex (m i) := μ.ex_nonneg _ (hm i)
  have split_mean (i : I) :
      μ.ex (f i) - μ.ex (m i) + (μ.ex (g i) - μ.ex (m i)) =
        μ.ex (fun z => |f i z - g i z|) := by
    rw [← Law.ex_sub, ← Law.ex_sub, ← Law.ex_add]
    apply Law.ex_congr
    intro z
    dsimp only [m]
    rcases le_total (f i z) (g i z) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc
    _ ≤ ((μ.iid I).ex (fun w => ∏ i ∈ S, f i (w i)) -
          (μ.iid I).ex (fun w => ∏ i ∈ S, m i (w i))) +
        ((μ.iid I).ex (fun w => ∏ i ∈ S, g i (w i)) -
          (μ.iid I).ex (fun w => ∏ i ∈ S, m i (w i))) := by
      rw [← Law.ex_sub, ← Law.ex_sub, ← Law.ex_add]
      apply Law.ex_mono
      intro w
      have hmP : ∀ i ∈ S, 0 ≤ m i (w i) := fun i _ => hm i _
      have h₁ : (∏ i ∈ S, m i (w i)) ≤ ∏ i ∈ S, f i (w i) :=
        prod_le_prod₀ hmP (fun i _ => mf i _)
      have h₂ : (∏ i ∈ S, m i (w i)) ≤ ∏ i ∈ S, g i (w i) :=
        prod_le_prod₀ hmP (fun i _ => mg i _)
      apply abs_le.mpr
      constructor <;> linarith only [h₁, h₂]
    _ ≤ A ^ (S.card - 1) * (∑ i ∈ S, (μ.ex (f i) - μ.ex (m i))) +
        A ^ (S.card - 1) * (∑ i ∈ S, (μ.ex (g i) - μ.ex (m i))) := by
      simp only [StarProd.iid_prod_finset]
      exact add_le_add
        (prod_drop S _ _ hA hm0 (fun i => μ.ex_mono (mf i)) hfA)
        (prod_drop S _ _ hA hm0 (fun i => μ.ex_mono (mg i)) hgA)
    _ = _ := by rw [← mul_add, ← sum_add_distrib]; simp only [split_mean]

variable [Fintype I] [Finite Z] [Nonempty Z]

theorem product_lipschitz_finset (S : Finset I) (f g : I → Z → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ i z, 0 ≤ f i z) (hg : ∀ i z, 0 ≤ g i z)
    (hfA : ∀ i, (unif Z).ex (f i) ≤ A) (hgA : ∀ i, (unif Z).ex (g i) ≤ A) :
    (unif (I → Z)).ex (fun w => |(∏ i ∈ S, f i (w i)) - (∏ i ∈ S, g i (w i))|) ≤
      A ^ (S.card - 1) * ∑ i ∈ S, (unif Z).ex (fun z => |f i z - g i z|) := by
  rw [unif_fun I Z]
  exact product_lipschitz_iid_finset (unif Z) S f g A hA hf hg hfA hgA

theorem product_lipschitz (f g : I → Z → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ i z, 0 ≤ f i z) (hg : ∀ i z, 0 ≤ g i z)
    (hfA : ∀ i, (unif Z).ex (f i) ≤ A) (hgA : ∀ i, (unif Z).ex (g i) ≤ A) :
    (unif (I → Z)).ex (fun w => |(∏ i, f i (w i)) - (∏ i, g i (w i))|) ≤
      A ^ (Fintype.card I - 1) * ∑ i, (unif Z).ex (fun z => |f i z - g i z|) := by
  simpa only [card_univ] using product_lipschitz_finset univ f g A hA hf hg hfA hgA

end Diameter250.Faster.Independent.StarLips
end

/- Sharper/StarVariation.lean -/
/-!
Variation of a star with a common output letter. For independent shifts the
letter stays fixed while we average the product difference over the blocks.
A common shift can then be absorbed by relabelling the output letter.
-/

noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.StarVariation
open Core StarBase

private theorem abs_swap {X Y : Type*} (μ : Law X) (ν : Law Y) (f k : Y → X → ℝ) :
    (μ.ex fun x => |(ν.ex fun y => f y x) - (ν.ex fun y => k y x)|) ≤
    (ν.ex fun y => μ.ex fun x => |f y x - k y x|) := by
  rw [Law.ex_comm ν μ (fun y x => |f y x - k y x|)]
  refine Law.ex_mono _ fun x => ?_
  rw [← Law.ex_sub]
  exact Law.abs_ex_le _ _

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] {F : Arr P n} {L : ℝ}

section
variable {I : Type} [Fintype I]

theorem variation_Jshift (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hLF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L) (s : I → A n) :
    (unif (I → Input P n)).ex (fun w => |J I F w - Jshift F s w|) ≤
      L ^ (Fintype.card I - 1) * ∑ i, changeF F (s i) := by
  classical
  let f (a : Fin n) (w : I → Input P n) := ∏ i, F (w i) a
  let k (a : Fin n) (w : I → Input P n) := ∏ i, shift F (s i) (w i) a
  let d (i : I) (a : Fin n) :=
    (unif (Input P n)).ex (fun z => |F z a - shift F (s i) z a|)
  have shifted (a : Fin n) (i : I) :
      (unif (Input P n)).ex (fun z => shift F (s i) z a) ≤ L := by
    have e : (unif (Input P n)).ex (fun z => shift F (s i) z a) =
        (unif (Input P n)).ex (fun z => F z ((s i).val a)) :=
      ex_unif_equiv (Equiv.arrowCongr (Equiv.refl P) (s i).val)
        (fun z => F z ((s i).val a))
    exact e.le.trans (hLF _)
  refine (abs_swap (unif (I → Input P n)) (unif (Fin n)) f k).trans ?_
  calc
    _ ≤ (unif (Fin n)).ex (fun a => L ^ (Fintype.card I - 1) * ∑ i, d i a) := by
      refine Law.ex_mono _ fun a => ?_
      exact StarLips.product_lipschitz (fun (_ : I) z => F z a)
        (fun i z => shift F (s i) z a) L hL (fun _ _ => hF _ _)
        (fun _ _ => hF _ _) (fun _ => hLF a) (shifted a)
    _ = _ := by
      rw [Law.ex_const_mul, Law.ex_sum _ univ d]
      refine congrArg (fun x : ℝ => L ^ (Fintype.card I - 1) * x) ?_
      exact sum_congr rfl fun i _ => Law.ex_comm (unif (Fin n)) (unif (Input P n))
        (fun a z => |F z a - shift F (s i) z a|)

omit [Fintype P] in
theorem Jshift_const (g : A n) (w : I → Input P n) :
    Jshift F (fun _ => g) w = J I F (fun i => move g (w i)) :=
  ex_unif_equiv g.val (fun a => ∏ i, F (move g (w i)) a)

end

theorem variation_J (I : Type) [Fintype I] (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hLF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L) (g : A n) :
    (unif (I → Input P n)).ex (fun w => |J I F w - J I F (fun i => move g (w i))|) ≤
      L ^ (Fintype.card I - 1) * Fintype.card I * changeF F g := by
  simpa only [Jshift_const, sum_const, card_univ, nsmul_eq_mul, mul_assoc] using
    variation_Jshift hL hF hLF (fun _ : I => g)

theorem variation_Jshift_iid (I : Type) [Fintype I]
    (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hLF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L) (ν : Law (A n)) :
    (ν.iid I).ex (fun s => (unif (I → Input P n)).ex (fun w => |J I F w - Jshift F s w|)) ≤
      L ^ (Fintype.card I - 1) * Fintype.card I * ν.ex (changeF F) := by
  have hs : (ν.iid I).ex (fun s => ∑ i, changeF F (s i)) = ∑ _i : I, ν.ex (changeF F) :=
    Law.ex_pi_sum (fun _ : I => ν) univ (fun _ => changeF F)
  refine ((ν.iid I).ex_mono (fun s => variation_Jshift hL hF hLF s)).trans_eq ?_
  rw [Law.ex_const_mul, hs, sum_const, card_univ, nsmul_eq_mul, mul_assoc]


end Diameter250.Faster.Independent.StarVariation
end

/- Sharper/StarStep.lean -/
/-!
The common-output construction before capping the lines. The losses are
finite, and use the pair law only through upper bounds on pair events.
All input and output averages here use the uniform probability measure.
-/
noncomputable section
open Babai.Alt
namespace Diameter250.Faster.Independent.StarStep
open Core StarBase

lemma excess_point {L D : ℝ} (hL : 0 ≤ L) (hD : 0 < D) (u v : ℝ) :
    max 0 (L * u - D) ≤ L * |u - v| + L ^ 2 * v ^ 2 / D := by
  have hs : L * v - D ≤ L ^ 2 * v ^ 2 / D := by
    rw [le_div_iff₀ hD]
    linarith only [sq_nonneg (L * v - D / 2), sq_nonneg D]
  exact max_le (by positivity)
    (by linarith only [hs, mul_le_mul_of_nonneg_left (le_abs_self (u - v)) hL])

/-- Averaging over the auxiliary relabellings incurs only their first
absolute moment and the relabelled second moment. -/
theorem excess {Z S : Type} (μ : Law Z) (σ : Law S) (f : Z → ℝ) (g : S → Z → ℝ)
    {L D V M : ℝ} (hL : 0 ≤ L) (hD : 0 < D)
    (hv : σ.ex (fun s => μ.ex (fun z => |f z - g s z|)) ≤ V)
    (hm : σ.ex (fun s => μ.ex (fun z => g s z ^ 2)) ≤ M) :
    μ.ex (fun z => max 0 (L * f z - D)) ≤ L * V + L ^ 2 * M / D := by
  have h (s : S) :
      μ.ex (fun z => max 0 (L * f z - D)) ≤
        L * μ.ex (fun z => |f z - g s z|) + L ^ 2 * μ.ex (fun z => g s z ^ 2) / D := by
    simpa only [Law.ex_add, Law.ex_div_const, Law.ex_const_mul] using
      μ.ex_mono fun z => excess_point hL hD (f z) (g s z)
  have hall := σ.const_le_ex h
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_div_const, Law.ex_const_mul] at hall
  exact hall.trans (add_le_add (mul_le_mul_of_nonneg_left hv hL)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg L)) hD.le))

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] {F H : Arr P n}
  {ν : Law (A n)} {L T B W D : ℝ}

theorem star_excess (I : Type) [Fintype I] (hn : 2 ≤ n)
    (hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hmeanF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ L)
    (hmax : ∀ z a, F z a ≤ W)
    (hW : W ^ Fintype.card I ≤ B ^ Fintype.card I * n) (hD : 0 < D) :
    (unif (I → Input P n)).ex (fun z => max 0 (L * J I F z - D)) ≤
      L * (L ^ (Fintype.card I - 1) * Fintype.card I * ν.ex (changeF F)) +
        L ^ 2 * ((4 * L ^ 2) ^ Fintype.card I + (L * B) ^ Fintype.card I) / D := by
  refine excess (unif (I → Input P n)) (ν.iid I) (J I F) (Jshift F) hL hD
    (StarVariation.variation_Jshift_iid I hL hF hmeanF ν) ?_
  rw [StarMoment.second I ν F]
  exact StarMomentBound.bound ν F hF hmeanF hmax hW
    (fun _ _ hab => StarPair.offdiag_law hn hmix hF hrow hab)

variable [DecidableEq P]

theorem line_excess (I : Type) [Fintype I] [DecidableEq I] (hn : 2 ≤ n)
    (hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a)
    (hmeanF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ L)
    (hline : ∀ z p a, (unif (Fin n)).ex (fun x => F (Function.update z p x) a) ≤ L)
    (hmax : ∀ z a, F z a ≤ W)
    (hW : W ^ (Fintype.card I - 1) ≤ B ^ (Fintype.card I - 1) * n) (hD : 0 < D)
    (d : I × P) :
    (unif (Input (I × P) n)).ex (fun w =>
      max 0 ((unif (Fin n)).ex (fun x => Jflat I F (Function.update w d x)) - D)) ≤
      L * (L ^ (Fintype.card I - 1 - 1) * ((Fintype.card I - 1 : ℕ) : ℝ) *
        ν.ex (changeF F)) +
      L ^ 2 * ((4 * L ^ 2) ^ (Fintype.card I - 1) + (L * B) ^ (Fintype.card I - 1)) / D := by
  obtain ⟨c, p⟩ := d
  have hc : Fintype.card (Rest c) = Fintype.card I - 1 := by
    unfold Rest
    rw [Fintype.card_subtype_compl (fun i : I => i = c)]
    simp
  let f := fun z : Rest c → Input P n => max 0 (L * J (Rest c) F z - D)
  calc
    _ ≤ (unif (Input (I × P) n)).ex
        (fun w => f (fun i => Function.curry w i.val)) := by
      refine Law.ex_mono _ fun w => max_le_max le_rfl (sub_le_sub ?_ le_rfl)
      exact StarLines.line_le hF hline w c p
    _ = (unif (Rest c → Input P n)).ex f := StarLines.ex_flat_rest c f
    _ ≤ _ := by
      have he := star_excess (Rest c) hn hmix hL hF hmeanF hrow hmax
        (B := B) (by rw [hc]; exact hW) hD
      rw [hc] at he
      exact he

/-- All bounds required by the line-cap argument, in one coordinate system. -/
theorem controls (I : Type) [Fintype I] [DecidableEq I] (hn : 2 ≤ n)
    (hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (hL : 0 ≤ L) (hF : ∀ z a, 0 ≤ F z a) (hH : ∀ z a, 0 ≤ H z a)
    (hmeanF : ∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L)
    (hmeanH : ∀ a, (unif (Input P n)).ex (fun z => H z a) ≤ L)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ L)
    (hline : ∀ z p a, (unif (Fin n)).ex (fun x => F (Function.update z p x) a) ≤ L)
    (hcut : ∀ z a, 0 < F z a → T ≤ H z a) (hT : 0 < T)
    (hmax : ∀ z a, F z a ≤ W)
    (hW : W ^ (Fintype.card I - 1) ≤ B ^ (Fintype.card I - 1) * n) (hD : 0 < D) :
    (∀ w, 0 ≤ Jflat I F w) ∧
    (avgF F) ^ Fintype.card I ≤ (unif (Input (I × P) n)).ex (Jflat I F) ∧
    (unif (Input (I × P) n)).ex (fun w => if 0 < Jflat I F w then (1 : ℝ) else 0) ≤
      (n : ℝ) * (L / T) ^ Fintype.card I ∧
    (∀ g : A n, (unif (Input (I × P) n)).ex (fun w => |Jflat I F w - Jflat I F (move g w)|) ≤
      L ^ (Fintype.card I - 1) * Fintype.card I * changeF F g) ∧
    (∀ d : I × P, (unif (Input (I × P) n)).ex (fun w =>
      max 0 ((unif (Fin n)).ex (fun x => Jflat I F (Function.update w d x)) - D)) ≤
      L * (L ^ (Fintype.card I - 1 - 1) * ((Fintype.card I - 1 : ℕ) : ℝ) *
        ν.ex (changeF F)) +
      L ^ 2 * ((4 * L ^ 2) ^ (Fintype.card I - 1) + (L * B) ^ (Fintype.card I - 1)) / D) := by
  refine ⟨fun w => StarMass.J_nonneg I hF (Function.curry w), ?_, ?_, ?_,
    line_excess I hn hmix hL hF hmeanF hrow hline hmax hW hD⟩
  · exact (StarMass.J_mass I hF).trans_eq (StarLines.ex_curry (J I F)).symm
  · exact (StarLines.ex_curry (fun w => if 0 < J I F w then (1 : ℝ) else 0)).le.trans
      (StarSparse.sparse I hF hH hmeanH hcut hT)
  · intro g
    exact (StarLines.ex_curry (fun w => |J I F w - J I F (fun i => move g (w i))|)).le.trans
      (StarVariation.variation_J I hL hF hmeanF g)

end Diameter250.Faster.Independent.StarStep
end
