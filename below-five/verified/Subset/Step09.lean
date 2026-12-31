import Subset.Step08

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/RaiseCore.lean -/
/-! A finite form of the tail argument. For each positive integer m, a
single step takes the tail bound at 1/(m-1) to a bound at 1/m. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.RaiseCore
variable {cfg : ShortTest.Settings}
open Core ShortTest

/-- The price inequalities are kept separate from the tensor construction.
The accuracy for the lifted tensor can be set after its line bound. -/
def Lift (cfg : ShortTest.Settings) (P : Type) [Fintype P] [DecidableEq P] (C : ℝ) : Prop :=
  ∀ {m : ℕ} {M B D t ε δ : ℝ}, 2 ≤ m →
    0 < M → 0 < B → 1 ≤ D → 0 < t → 0 < ε → 0 < δ →
    (↑(m * Fintype.card P) : ℝ) *
      (C * (C ^ (m - 1 - 1) * ((m - 1 : ℕ) : ℝ) * δ) +
       C ^ 2 * ((4 * C ^ 2) ^ (m - 1) + (C * B) ^ (m - 1)) / D)
        ≤ (M / 2) ^ m / 2 →
    (2:ℝ) ^ (m * Fintype.card P) * (C ^ (m - 1) * m * δ) ≤ ε / 2 →
    ∀ (c : Fin m × P) {n : ℕ} [NeZero n] {b V : Law (A n)} {X : Arr P n},
      100 ≤ n → Inputs cfg b V → lines X C →
      M ≤ weight (ker X (t * (n:ℝ) ^ (1 / (m:ℝ)) / n)) →
      weight (ker X (B * (n:ℝ) ^ (1 / ((m - 1 : ℕ):ℝ)) / n)) ≤ M / 2 →
      2 * Real.sqrt (C * b.ex (err X)) ≤ δ →
      2 * Real.sqrt (C * V.ex (err X)) ≤ δ →
      ∃ Y : Arr (Rest c) n, lines Y D ∧ (M / 2) ^ m / 2 ≤ mass Y ∧
        centre Y ≤ D * ((n : ℝ) * (C / (t * (n:ℝ) ^ (1 / (m:ℝ)))) ^ m) ∧
        b.ex (err Y) + V.ex (err Y) ≤ ε

/-- A tail bound at the indicated exponent with constants independent of n. -/
def Tail (cfg : ShortTest.Settings) (P : Type) [Fintype P] [DecidableEq P] (C M : ℝ) (j : ℕ) : Prop :=
  ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n}, Inputs cfg b V → lines X C →
      b.ex (err X) + V.ex (err X) ≤ ε → weight (ker X (B * (n:ℝ) ^ (1/(j:ℝ)) / n)) ≤ M

lemma rest_size {m : ℕ} {P : Type} [Fintype P] [DecidableEq P]
    (hm : 2 ≤ m) (c : Fin m × P) :
    2 * Fintype.card P - 1 ≤ Fintype.card (Rest c) := by
  unfold Rest
  rw [Fintype.card_subtype_compl (fun x : Fin m × P => x = c)]
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_eq] using
    Nat.sub_le_sub_right (Nat.mul_le_mul_right (Fintype.card P) hm) 1

theorem convert_tail {P : Type} [Fintype P] [DecidableEq P] {C M : ℝ} {j : ℕ}
    (tail : Tail cfg P C M j) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] {b V : Law (A n)} {X : Arr P n}, Inputs cfg b V → lines X C →
        b.ex (err X) + V.ex (err X) ≤ ε →
        weight (ker X (B * (n:ℝ) ^ (1/(j:ℝ) - 1))) ≤ M := by
  obtain ⟨B, ε, hb, he, good⟩ := tail
  refine ⟨B, ε, hb, he, ?_⟩
  filter_upwards [good] with n h
  intro nz b V X inputs linesX errX
  rw [Real.rpow_sub_one (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0), ← mul_div_assoc]
  exact h inputs linesX errX

end Diameter250.Faster.Independent.RaiseCore
end

/- Sharper/StarBase.lean -/
/-! Fully normalized arrays for the common-output product construction. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.StarBase
open Core
variable {n : ℕ} [NeZero n] {P : Type} [Fintype P]

def avgF (F : Arr P n) : ℝ :=
  (unif (Input P n)).ex fun z => (unif (Fin n)).ex fun a => F z a

def changeF (F : Arr P n) (g : A n) : ℝ :=
  (unif (Input P n)).ex fun z => (unif (Fin n)).ex fun a => |F z a - shift F g z a|

def Q (F : Arr P n) (a b : Fin n) : ℝ :=
  (unif (Input P n)).ex fun z => F z a * F z b

def J (I : Type) [Fintype I] (F : Arr P n) (w : I → Input P n) : ℝ :=
  (unif (Fin n)).ex fun a => ∏ i, F (w i) a

def Jshift {I : Type} [Fintype I] (F : Arr P n) (s : I → A n) (w : I → Input P n) : ℝ :=
  (unif (Fin n)).ex fun a => ∏ i, shift F (s i) (w i) a

def Jflat (I : Type) [Fintype I] (F : Arr P n) (w : Input (I × P) n) : ℝ :=
  J I F (Function.curry w)

end Diameter250.Faster.Independent.StarBase
end

/- Sharper/JoinBounds.lean -/
/-!
The two marginal bounds for the tensor join. To estimate the left
marginal fix any input position c and exchange that input with a fresh
uniform letter. Summing the line estimate costs exactly the factor n
in Core.left. For Core.right the column estimate applies before averaging.
The left estimate needs a position c, including when the other inputs
form an empty tuple.
-/

noncomputable section
open Finset Equiv
namespace Diameter250.Faster.Independent.JoinBounds
open Diameter250.Faster.Independent.Core

variable {P : Type} {n : ℕ} {X : Arr P n} {A τ : ℝ}

theorem ker_nonneg (X : Arr P n) (τ : ℝ) (z : Input P n) (i : Fin n) :
    0 ≤ ker X τ z i := le_max_left _ _

theorem ker_le (X : Arr P n) (ht : 0 < τ) (z : Input P n) (i : Fin n) :
    ker X τ z i ≤ X z i ^ 2 :=
  max_le (sq_nonneg _) (sub_le_self _ ht.le)

theorem sum_ker_le (X : Arr P n) (ht : 0 < τ) (z : Input P n) :
    ∑ i, ker X τ z i ≤ ∑ i, X z i ^ 2 :=
  sum_le_sum fun i _ => ker_le X ht z i

variable [Fintype P] [NeZero n]

theorem weight_le (X : Arr P n) (ht : 0 < τ) : weight (ker X τ) ≤ mass X :=
  (unif (Input P n)).ex_mono (sum_ker_le X ht)

theorem left_nonneg (X : Arr P n) (τ : ℝ) (i : Fin n) :
    0 ≤ left (ker X τ) i :=
  mul_nonneg (Nat.cast_nonneg _) ((unif (Input P n)).ex_nonneg _
    (fun z => ker_nonneg X τ z i))

variable [DecidableEq P]

theorem mass_le (hl : lines X A) : mass X ≤ A :=
  (unif (Input P n)).ex_le_const hl.1

theorem right_nonneg (c : P) (X : Arr P n) (τ : ℝ) (i : Fin n) :
    0 ≤ right c (ker X τ) i :=
  (unif (Input (Rest c) n)).ex_nonneg _ fun y =>
    sum_nonneg fun j _ => ker_nonneg X τ (fill c i y) j

theorem right_le (c : P) (hl : lines X A) (ht : 0 < τ) (i : Fin n) :
    right c (ker X τ) i ≤ A :=
  (unif (Input (Rest c) n)).ex_le_const fun y =>
    (sum_ker_le X ht (fill c i y)).trans (hl.1 _)

/-- Updating any fixed coordinate by a fresh uniform letter preserves
the uniform input law. -/
theorem ex_update (c : P) (φ : Input P n → ℝ) :
    (unif (Input P n)).ex (fun z =>
      (unif (Fin n)).ex fun a => φ (Function.update z c a)) =
    (unif (Input P n)).ex φ := by
  let swapCell : Input P n × Fin n → Input P n × Fin n :=
    fun p => (Function.update p.1 c p.2, p.1 c)
  have invol : Function.Involutive swapCell := by
    rintro ⟨z,a⟩
    simp [swapCell]
  let e : Equiv.Perm (Input P n × Fin n) := ⟨swapCell, swapCell, invol, invol⟩
  have h := ex_unif_equiv e (fun p => φ p.1)
  rw [ex_unif_pair, ex_unif_pair] at h
  simp only [Law.ex_const] at h
  exact h

theorem sum_update (c : P) (φ : Input P n → ℝ) :
    (unif (Input P n)).ex (fun z => ∑ a : Fin n, φ (Function.update z c a)) =
      n * (unif (Input P n)).ex φ := by
  rw [← ex_update c φ, ← Law.ex_const_mul]
  apply Law.ex_congr
  intro z
  simpa only [Fintype.card_fin] using
    sum_eq_card_mul_ex_unif (fun a : Fin n => φ (Function.update z c a))

theorem left_le (c : P) (hl : lines X A) (ht : 0 < τ) (i : Fin n) :
    left (ker X τ) i ≤ A := by
  unfold left
  rw [← sum_update c (fun z => ker X τ z i)]
  apply Law.ex_le_const
  intro z
  exact (sum_le_sum fun a _ => ker_le X ht (Function.update z c a) i).trans (hl.2 z c i)


end Diameter250.Faster.Independent.JoinBounds
end

/- Sharper/RaiseLines.lean -/
/-! The line bounds in the normalisation used for the common-output product. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.RaiseLines
open Core StarBase

private lemma scaled_average {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    (unif (Fin n)).ex (fun a => (n:ℝ) * f a) = ∑ a, f a := by
  rw [Law.ex_const_mul]
  simpa only [Fintype.card_fin] using (sum_eq_card_mul_ex_unif f).symm

/-- For a fixed output, average a single input line before averaging the
other inputs. This is the one place where a nonempty input set is needed. -/
theorem scaled {n : ℕ} [NeZero n] {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {X : Arr P n} {L : ℝ} (hx : lines X L) :
    (∀ z a, 0 ≤ (n:ℝ) * X z a ^ 2) ∧
    (∀ a, (unif (Input P n)).ex (fun z => (n:ℝ) * X z a ^ 2) ≤ L) ∧
    (∀ z, (unif (Fin n)).ex (fun a => (n:ℝ) * X z a ^ 2) ≤ L) ∧
    (∀ z p a, (unif (Fin n)).ex (fun x => (n:ℝ) * X (Function.update z p x) a ^ 2) ≤ L) ∧
    (∀ z a, (n:ℝ) * X z a ^ 2 ≤ L * n) := by
  refine ⟨fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨p⟩ := ‹Nonempty P›
    rw [Law.ex_const_mul, ← JoinBounds.sum_update p (fun z => X z a ^ 2)]
    exact (unif (Input P n)).ex_le_const (fun z => hx.2 z p a)
  · intro z
    rw [scaled_average (fun a => X z a ^ 2)]
    exact hx.1 z
  · intro z p a
    rw [scaled_average (fun x => X (Function.update z p x) a ^ 2)]
    exact hx.2 z p a
  · intro z a
    rw [mul_comm L]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (single_le_sum (f := fun i => X z i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a)).trans (hx.1 z)

end Diameter250.Faster.Independent.RaiseLines
end

/- Sharper/RaiseMass.lean -/
/-! Selecting a bounded excess of the squared array. -/
noncomputable section
namespace Diameter250.Faster.Independent.RaiseMass
open Core StarBase

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] {X : Arr P n} {M T W : ℝ}

/-- Convert the counting sum over the output to the fully normalised mean. -/
theorem tail (X : Arr P n) (W : ℝ) :
    weight (ker X (W/n)) = avgF (fun z a => max 0 ((n:ℝ) * X z a ^ 2 - W)) := by
  unfold weight avgF
  apply Law.ex_congr
  intro z
  rw [sum_eq_card_mul_ex_unif, Fintype.card_fin, ← Law.ex_const_mul]
  apply Law.ex_congr
  intro a
  rw [ker, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero, mul_sub,
    ← mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

theorem selected (hT : 0 < T) (hl : M ≤ weight (ker X (T/n)))
    (hu : weight (ker X (W/n)) ≤ M / 2) :
    M / 2 ≤ avgF (fun z a => min (max 0 ((n:ℝ)*X z a ^ 2 - T)) W) := by
  rw [tail] at hl hu
  refine le_trans (b := avgF (fun z a => max 0 ((n:ℝ)*X z a ^ 2 - T)) -
      avgF (fun z a => max 0 ((n:ℝ)*X z a ^ 2 - W))) (by linarith only [hl, hu]) ?_
  unfold avgF
  rw [← Law.ex_sub]
  apply Law.ex_mono
  intro z
  rw [← Law.ex_sub]
  apply Law.ex_mono
  intro a
  have h : 0 ≤ (n:ℝ) * X z a ^ 2 := by positivity
  refine le_min (sub_le_self _ (le_max_left _ _)) ?_
  rw [sub_le_iff_le_add]
  have hw := le_max_right (0:ℝ) ((n:ℝ) * X z a ^ 2 - W)
  exact max_le (by linarith only [hw, h]) (by linarith only [hw, hT])

theorem empty (hu : ∀ z a, (n:ℝ)*X z a ^ 2 ≤ W) : weight (ker X (W/n)) = 0 := by
  rw [tail]
  have h (z : Input P n) (a : Fin n) : max 0 ((n:ℝ) * X z a ^ 2 - W) = 0 :=
    max_eq_left (sub_nonpos.mpr (hu z a))
  simp only [avgF, h, Law.ex_const]

end Diameter250.Faster.Independent.RaiseMass
end

/- Sharper/RaisePrice.lean -/
namespace Diameter250.Faster.Independent.RaisePrice

private theorem allocate {Z L A B W K M : ℝ} (hZ : 0 < Z) (hL : 0 < L)
    (hA : 0 < A) (hB : 0 < B) (hW : 0 < W) (hK : 0 < K) (hM : 0 < M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      Z * (L * (A * δ) + B / D) ≤ M / 2 ∧ W * (K * δ) ≤ ε := by
  let D := max 1 (Z * B / (M / 4))
  have hD : 1 ≤ D := le_max_left _ _
  have hcap : Z * (B / D) ≤ M / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hD), mul_comm (M / 4)]
    exact (div_le_iff₀ (by positivity : 0 < M / 4)).mp (le_max_right _ _)
  refine ⟨D, hD, ?_⟩
  intro ε hε
  let δ := min (M / 4 / (Z * L * A)) (ε / (W * K))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, ?_, ?_⟩
  · have hline : Z * (L * (A * δ)) ≤ M / 4 := by
      rw [← mul_assoc, ← mul_assoc, mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < Z * L * A)).mp (min_le_left _ _)
    rw [mul_add]
    linarith only [hcap, hline]
  · rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < W * K)).mp (min_le_right _ _)

/-- Fix the line cap before prescribing an accuracy for the new tensor.
The two terms of the mass loss get a quarter of the initial mass each. -/
theorem choose {L B M : ℝ} {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hL : 0 < L) (hB : 0 < B) (hM : 0 < M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      (↑(m*q) : ℝ) * (L * (L ^ (m - 1 - 1) * ((m - 1 : ℕ) : ℝ) * δ) +
        L ^ 2 * ((4 * L ^ 2) ^ (m - 1) + (L * B) ^ (m - 1)) / D) ≤ M / 2 ∧
      (2:ℝ) ^ (m*q) * (L ^ (m - 1) * m * δ) ≤ ε := by
  have hm' : 0 < m := by omega
  have hq' : 0 < q := by omega
  have hprev : 0 < m - 1 := by omega
  apply allocate <;> positivity

end Diameter250.Faster.Independent.RaisePrice

/- Sharper/RaiseScale.lean -/
/-! The two power scales in the common-output construction. -/
noncomputable section
namespace Diameter250.Faster.Independent.RaiseScale

/-- The upper clipping threshold gives exactly the diagonal moment allowance. -/
theorem top {m n : ℕ} (hm : 2 ≤ m) (B : ℝ) :
    (B * (n : ℝ) ^ (1 / ((m - 1 : ℕ) : ℝ))) ^ (m - 1) ≤ B ^ (m - 1) * n := by
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by omega : m - 1 ≠ 0)]

/-- A single lower cutoff coefficient controls the centre for every alphabet size. -/
theorem choose {m : ℕ} {L D ε : ℝ} (hm : 2 ≤ m) (hL : 0 < L) (hD : 0 < D) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, NeZero n →
      D * ((n : ℝ) * (L / (t * (n : ℝ) ^ (1 / (m : ℝ)))) ^ m) ≤ ε := by
  have hm0 : m ≠ 0 := by omega
  let t := (D * L ^ m / ε) ^ ((m : ℝ)⁻¹)
  have ht : t ^ m = D * L ^ m / ε := Real.rpow_inv_natCast_pow (by positivity) hm0
  refine ⟨t, by unfold t; positivity, ?_⟩
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.out
  rw [div_pow, mul_pow, ht, one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) hm0]
  apply le_of_eq
  field_simp

end Diameter250.Faster.Independent.RaiseScale
end

/- Sharper/RaiseBudget.lean -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.RaiseBudget
open Core

/-- The same tolerance works for both relabellings independently of the shape
of the input array and the size of the alphabet. -/
theorem «change» {C δ : ℝ} (hc : 1 ≤ C) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} [NeZero n] {P : Type} [Fintype P]
      {X : Arr P n} {b V : Law (A n)}, b.ex (err X) + V.ex (err X) ≤ ε →
      2 * Real.sqrt (C * b.ex (err X)) ≤ δ ∧ 2 * Real.sqrt (C * V.ex (err X)) ≤ δ := by
  have hp : 0 < C := zero_lt_one.trans_le hc
  refine ⟨(δ / 2) ^ 2 / C, by positivity, ?_⟩
  intro n _ P _ X b V h
  have pos (μ : Law (A n)) : 0 ≤ μ.ex (err X) := by
    unfold err Core.dist
    exact μ.ex_nonneg _ fun _ => Law.ex_nonneg _ _ fun _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  have bound (x : ℝ) (hx : x ≤ (δ / 2) ^ 2 / C) :
      2 * Real.sqrt (C * x) ≤ δ := by
    have hs : C * x ≤ (δ / 2) ^ 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp hx
    have hu := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (by positivity : 0 ≤ δ / 2)] at hu
    linarith only [hu]
  exact ⟨bound _ ((le_add_of_nonneg_right (pos V)).trans h),
    bound _ ((le_add_of_nonneg_left (pos b)).trans h)⟩

end Diameter250.Faster.Independent.RaiseBudget
end

/- Sharper/RaiseIter.lean -/
/-! A finite induction on the reciprocal scale replaces the limiting
subsequence argument. The upper cutoff for one step is supplied by the
preceding scale with tolerance M/2. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.RaiseIter
variable {cfg : ShortTest.Settings}
open Core ShortTest RaiseCore

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C M : ℝ}

theorem base_tail (hc : 1 ≤ C) (hM : 0 < M) : Tail cfg P C M 1 := by
  refine ⟨C, 1, zero_lt_one.trans_le hc, zero_lt_one, Eventually.of_forall ?_⟩
  intro n nz b V X _ hx _
  have hmax := (RaiseLines.scaled hx).2.2.2.2
  rw [Nat.cast_one, div_one, Real.rpow_one, RaiseMass.empty hmax]
  exact hM.le

theorem step (hq : 2 ≤ Fintype.card P) (above : Above cfg (2 * Fintype.card P - 1))
    (hc : 1 ≤ C) (lift : Lift cfg P C) (hM : 0 < M)
    {m : ℕ} (hm : 2 ≤ m) (prev : Tail cfg P C (M / 2) (m - 1)) : Tail cfg P C M m := by
  obtain ⟨B, η, hb, heta, hprev⟩ := prev
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hp : 0 < (M / 2) ^ m := by positivity
  obtain ⟨D, hD, pay⟩ := RaisePrice.choose hm hq hc' hb hp
  let c : Fin m × P := (⟨0, by omega⟩, Classical.choice (inferInstance : Nonempty P))
  have hr := rest_size hm c
  letI : Nonempty (Rest c) := Fintype.card_pos_iff.mp (by omega)
  let a : ℝ := min 1 ((M / 2) ^ m / 4)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hac : a ≤ (M / 2) ^ m / 4 := min_le_right _ _
  obtain ⟨ε, he, forbids⟩ := above hr hD ha ha1
  obtain ⟨t, ht, small⟩ := RaiseScale.choose hm hc' (zero_lt_one.trans_le hD)
    (by positivity : 0 < a / 4)
  obtain ⟨δ, hd, price, relabel⟩ := pay (ε / 2) (by positivity)
  obtain ⟨ρ, hrho, budget⟩ := RaiseBudget.change hc hd
  refine ⟨t, min η ρ, ht, lt_min heta hrho, ?_⟩
  filter_upwards [hprev, forbids, eventually_ge_atTop 100] with n upper ban hn
  intro nz b V X inp hx cost
  have up := upper inp hx (cost.trans (min_le_left _ _))
  obtain ⟨hb', hv'⟩ := budget (cost.trans (min_le_right _ _))
  by_contra! heavy
  obtain ⟨Y, hy, hym, hyc, hye⟩ :=
    lift hm hM hb hD ht he hd price relabel c hn inp hx heavy.le up hb' hv'
  have hyc' : centre Y ≤ a / 4 := hyc.trans (small n nz)
  exact ban inp hy (by linarith only [hym, hyc', hac, ha]) hyc' hye

theorem iter (hq : 2 ≤ Fintype.card P) (above : Above cfg (2 * Fintype.card P - 1))
    (hc : 1 ≤ C) (lift : Lift cfg P C) (M : ℝ) (hM : 0 < M)
    (j : ℕ) (hj : 1 ≤ j) : Tail cfg P C M j := by
  induction j, hj using Nat.le_induction generalizing M with
  | base => exact base_tail hc hM
  | succ m hm ih =>
    apply step hq above hc lift hM (by omega)
    exact ih (M / 2) (by positivity)

end Diameter250.Faster.Independent.RaiseIter
end

/- Sharper/RaiseBounds.lean -/
noncomputable section
namespace Diameter250.Faster.Independent.RaiseBounds
open Core StarBase

/-- Capping the positive excess preserves all input and output mean
bounds, and its support lies above the lower cutoff. -/
theorem bounds {n : ℕ} [NeZero n] {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {X : Arr P n} {L T W : ℝ} (hx : lines X L) (ht : 0 < T) (hw : 0 < W) :
    let H : Arr P n := fun z a => (n:ℝ) * X z a ^ 2
    let F : Arr P n := fun z a => min (max 0 (H z a - T)) W
    (∀ z a, 0 ≤ F z a) ∧ (∀ z a, 0 ≤ H z a) ∧
    (∀ a, (unif (Input P n)).ex (fun z => F z a) ≤ L) ∧
    (∀ a, (unif (Input P n)).ex (fun z => H z a) ≤ L) ∧
    (∀ z, (unif (Fin n)).ex (F z) ≤ L) ∧
    (∀ z p a, (unif (Fin n)).ex (fun x => F (Function.update z p x) a) ≤ L) ∧
    (∀ z a, 0 < F z a → T ≤ H z a) ∧ (∀ z a, F z a ≤ W) := by
  intro H F
  obtain ⟨hn, hm, hr, hl, _⟩ := RaiseLines.scaled hx
  have hle (z : Input P n) (a : Fin n) : F z a ≤ H z a :=
    (min_le_left _ W).trans (max_le (hn z a) (sub_le_self _ ht.le))
  refine ⟨fun _ _ => le_min (le_max_left _ _) hw.le, hn, ?_, hm, ?_, ?_, ?_,
    fun _ _ => min_le_right _ _⟩
  · intro a
    exact le_trans (Law.ex_mono _ (fun z => hle z a)) (hm a)
  · intro z
    exact le_trans (Law.ex_mono _ (hle z)) (hr z)
  · intro z p a
    exact le_trans (Law.ex_mono _ (fun x => hle (Function.update z p x) a)) (hl z p a)
  · intro z a h
    have hp : 0 < max 0 (H z a - T) := h.trans_le (min_le_left _ _)
    exact (sub_pos.mp ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))).le

end Diameter250.Faster.Independent.RaiseBounds
end

/- Sharper/StarPair.lean -/
/-! Off-diagonal estimate for the common-output product. Only an upper
bound on the image probabilities of ordered distinct pairs is needed. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.StarPair
open Core StarBase

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P]
variable {F : Arr P n}

theorem Q_nonneg (hf : ∀ z a, 0 ≤ F z a) (i j : Fin n) : 0 ≤ Q F i j :=
  Law.ex_nonneg _ _ fun z => mul_nonneg (hf z i) (hf z j)

theorem mixed_nonneg (ν : Law (A n)) (hf : ∀ z a, 0 ≤ F z a) (a b : Fin n) :
    0 ≤ ν.ex (fun v => Q F (v.val a) (v.val b)) :=
  ν.ex_nonneg _ fun _ => Q_nonneg hf _ _

/-- The sum over all ordered pairs is the second moment of the row sum. -/
theorem sum_Q (F : Arr P n) :
    ∑ i, ∑ j, Q F i j = (unif (Input P n)).ex (fun z => (∑ i, F z i) ^ 2) := by
  simp only [Q, ← Law.ex_sum]
  apply Law.ex_congr
  intro z
  rw [pow_two, sum_mul]
  simp only [mul_sum]

omit [NeZero n] in
/-- The diagonal event is impossible. Thus the same upper bound works
when testing against an arbitrary nonnegative function on all pairs. -/
theorem pair_test {ν : Law (A n)} {a b : Fin n} (hab : a ≠ b)
    {p : ℝ} (hp : 0 ≤ p)
    (hmix : ∀ i j, i ≠ j → ν.ex (event₂ a b i j) ≤ p)
    (D : Fin n → Fin n → ℝ) (hD : ∀ i j, 0 ≤ D i j) :
    ν.ex (fun v => D (v.val a) (v.val b)) ≤ (∑ i, ∑ j, D i j) * p := by
  have hall (i j : Fin n) : ν.ex (event₂ a b i j) ≤ p := by
    by_cases hij : i = j
    · subst j
      refine ν.ex_le_const fun v => ?_
      have hx : ¬ (v.val a = i ∧ v.val b = i) :=
        fun h => hab (v.val.injective (h.1.trans h.2.symm))
      simpa only [event₂, ite_eq_right hx] using hp
    · exact hmix i j hij
  calc
    _ = ∑ i, ∑ j, D i j * ν.ex (event₂ a b i j) := by
      simp only [← Law.ex_const_mul, ← Law.ex_sum]
      refine ν.ex_congr fun v => ?_
      rw [sum_eq_single (v.val a)]
      · rw [sum_eq_single (v.val b)]
        · simp [event₂]
        · intro j _ hj
          simp [event₂, Ne.symm hj]
        · simp
      · intro i _ hi
        simp [event₂, Ne.symm hi]
      · simp
    _ ≤ _ := by
      simp only [sum_mul]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hall i j) (hD i j)

/-- A general estimate retaining the pair probability and row-sum scales. -/
theorem offdiag_scaled {ν : Law (A n)} {a b : Fin n} (hab : a ≠ b)
    {p : ℝ} (hp : 0 ≤ p)
    (hmix : ∀ i j, i ≠ j → ν.ex (event₂ a b i j) ≤ p)
    {A : ℝ} (hf : ∀ z i, 0 ≤ F z i)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ A) :
    ν.ex (fun v => Q F (v.val a) (v.val b)) ≤ (A * n) ^ 2 * p := by
  refine (pair_test (ν := ν) hab hp hmix (Q F) (Q_nonneg hf)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hp
  rw [sum_Q]
  refine Law.ex_le_const _ fun z => ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr := hrow z
  rw [ex_unif, Fintype.card_fin, div_le_iff₀ hn] at hr
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => hf z i) hr 2

theorem offdiag_law {ν : Law (A n)} (hn : 2 ≤ n)
    (hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    {A : ℝ} (hf : ∀ z i, 0 ≤ F z i)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ A)
    {a b : Fin n} (hab : a ≠ b) :
    ν.ex (fun v => Q F (v.val a) (v.val b)) ≤ 4 * A ^ 2 := by
  refine (offdiag_scaled (ν := ν) hab (by positivity : 0 ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (fun i j hij => hmix a b i j hab hij) hf hrow).trans ?_
  have ht : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hd : 0 < (n : ℝ) - 1 := by linarith
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
    Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc, ← div_eq_mul_inv,
    div_le_iff₀ (mul_pos hd hn')]
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hn'.le (sq_nonneg A))]

variable {B : Finset (A n)} {μ : Babai.Law B} {ε : ℝ}

omit [NeZero n] in
theorem pair_upper (hmix : μ.Mixes (Tuples n 2) ε) (he : ε ≤ 1)
    (a b i j : Fin n) (hab : a ≠ b) (hij : i ≠ j) :
    (JointWords.words μ).ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹ := by
  rw [JointWords.words_ex]
  have ht := (abs_le.mp (Babai.Law.mixes_iff.mp (hmix.weaken he)
    (pair a b hab) (pair i j hij))).2
  have hv : (fun v : A n => if v • pair a b hab = pair i j hij then (1:ℝ) else 0) =
      event₂ a b i j := by
    ext v
    simp only [pair_eq, event₂]
  erw [hv, tuple_card] at ht
  linarith only [ht]

theorem offdiag (hn : 2 ≤ n) (hmix : μ.Mixes (Tuples n 2) ε) (he : ε ≤ 1)
    {A : ℝ} (hf : ∀ z i, 0 ≤ F z i)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ A)
    {a b : Fin n} (hab : a ≠ b) :
    (JointWords.words μ).ex (fun v => Q F (v.val a) (v.val b)) ≤ 4 * A ^ 2 :=
  offdiag_law hn (pair_upper hmix he) hf hrow hab

end Diameter250.Faster.Independent.StarPair
end

/- Sharper/RaiseBridge.lean -/
noncomputable section
open Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.RaiseBridge
variable {cfg : ShortTest.Settings}
open Core

/-- The test law bounds every ordered distinct pair event as required by the star estimate. -/
theorem upper {n : ℕ} [NeZero n] {b V : Law (A n)}
    (hn : 100 ≤ n) (h : ShortTest.Inputs cfg b V) (a b' i j : Fin n)
    (hab : a ≠ b') (hij : i ≠ j) :
    V.ex (event₂ a b' i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹ := by
  have he : precision n 2 ≤ 1 := (precision_small hn (by decide : 1 ≤ 2)).trans (by norm_num)
  have hu := StarPair.pair_upper h.2.2 he a b' i j hab hij
  rw [JointWords.words_ex] at hu
  exact hu

end Diameter250.Faster.Independent.RaiseBridge
end
