import Formation.Step29
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/BlockAux.lean -/
/-!
# The auxiliary tuples fit the identity-atom bound

In paper.tex, lines 1633–1643, the auxiliary level is obtained by rounding
down the extra number of letters. Lines 2560–2563 and 2772–2777 specify
the extra rate and allow a start at any of the four values of `d`.
-/

namespace Six.BlockAux

open Real Six.BlockRound
noncomputable section

def auxSize (t : ℕ → ℕ) (β ε : ℝ) (m : ℕ) : ℕ :=
  t m + ⌊(β + ε) * (t m : ℝ) / ((m : ℝ) + 1)⌋₊

section
variable {t : ℕ → ℕ} {β B ε : ℝ} {d m M : ℕ}

theorem aux_covers (hgap : (m : ℝ) + 1 ≤ ε * (t m : ℝ))
    (hstep : t (m+1) = ⌈(1 + β / ((m : ℝ)+1)) * (t m : ℝ)⌉₊) :
    t (m+1) ≤ auxSize t β ε m := by
  have h := Nat.lt_floor_add_one ((β + ε) * (t m : ℝ) / ((m : ℝ)+1))
  have he := (one_le_div (show 0 < (m : ℝ)+1 by positivity)).mpr hgap
  have hsplit : (β + ε) * (t m : ℝ) / ((m : ℝ)+1) =
      β * (t m : ℝ) / ((m : ℝ)+1) + ε * (t m : ℝ) / ((m : ℝ)+1) := by ring
  rw [hstep, Nat.ceil_le, auxSize, Nat.cast_add, add_mul 1, one_mul, div_mul_eq_mul_div]
  linarith only [h, he, hsplit]

theorem aux_le_exp (hdm : d ≤ m) (hmM : m < M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (he : 0 ≤ ε)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    (auxSize t β ε m : ℝ) ≤ Real.exp ((B + ε) * H d M) *
      ((t d : ℝ) + ((M - d : ℕ) : ℝ)) := by
  have hBe := add_nonneg (hb.trans hbB) he
  have hm := block_upper_G_ceil (t := t) hdm hb (hbB.trans (le_add_of_nonneg_right he))
    (fun i hi hi' => hstep i hi (hi'.trans hmM))
  have hfactor : 0 ≤ 1 + (B + ε) / ((m : ℝ)+1) := by positivity
  have hG := (G_mono (Nat.le_succ_of_le hdm) hmM hBe).trans (G_le_exp d M hBe)
  calc
    (auxSize t β ε m : ℝ) ≤ (1 + (B + ε) / ((m : ℝ)+1)) * (t m : ℝ) := by
      have hf := Nat.floor_le (show 0 ≤ (β + ε) * (t m : ℝ) / ((m : ℝ)+1) by positivity)
      rw [auxSize, Nat.cast_add, add_mul 1, one_mul, div_mul_eq_mul_div]
      exact add_le_add_right (hf.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add_left hbB ε) (by positivity)) (by positivity))) _
    _ ≤ (1 + (B + ε) / ((m : ℝ)+1)) *
        (G d m (B + ε) * ((t d : ℝ) + ((m - d : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hm hfactor
    _ = G d (m+1) (B + ε) * ((t d : ℝ) + ((m - d : ℕ) : ℝ)) := by
      rw [G_succ hdm]
      ring
    _ ≤ _ := mul_le_mul hG (add_le_add_right
      (Nat.cast_le.mpr (Nat.sub_le_sub_right hmM.le d)) _) (by positivity) (Real.exp_pos _).le

end

open Six.BlockNext Six.BlockCap

/-- The real multiplier from the harmonic upper bound. -/
def factor (i : Fin 4) : ℝ := Real.exp ((B i + 0.000003) * H (d i) (M i))

/-- The first threshold covers the floor/ceiling difference. The second
absorbs the additive error accumulated in all the preceding powers. -/
def rowCutoff (i : Fin 4) : ℕ :=
  ⌊max ((M i : ℝ) / 0.000003)
    (factor i * ((M i - d i : ℕ) : ℝ) / (nu i - factor i))⌋₊ + 1

def cutoff : ℕ := Finset.univ.sup rowCutoff

/-- A single threshold works for every block and every intermediate power,
including the fourth row extended through exponent 0.125. -/
theorem aux_bounds (i : Fin 4) {t : ℕ → ℕ} {β : ℝ} (hb : 0 ≤ β) (hbB : β ≤ B i)
    (ht : cutoff ≤ t (d i))
    (hstep : ∀ j, d i ≤ j → j < M i →
      t (j+1) = ⌈(1 + β / ((j : ℝ)+1)) * (t j : ℝ)⌉₊)
    {m : ℕ} (hdm : d i ≤ m) (hmM : m < M i) :
    t (m+1) ≤ auxSize t β 0.000003 m ∧
    (auxSize t β 0.000003 m : ℝ) < nu i * (t (d i) : ℝ) := by
  have hi : rowCutoff i ≤ cutoff := Finset.le_sup (Finset.mem_univ i)
  have hcut : max ((M i : ℝ) / 0.000003)
      (factor i * ((M i - d i : ℕ) : ℝ) / (nu i - factor i)) < (t (d i) : ℝ) := by
    apply lt_of_lt_of_le _ (Nat.cast_le (α := ℝ) |>.mpr (hi.trans ht))
    rw [rowCutoff, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hcut
  constructor
  · have hdm' := block_mono_ceil (t := t) hdm hb (fun j hj hj' => hstep j hj (hj'.trans hmM))
    have hm : (m : ℝ) + 1 ≤ (M i : ℝ) := by exact_mod_cast hmM
    apply aux_covers _ (hstep m hdm hmM)
    calc
      (m : ℝ) + 1 ≤ M i := hm
      _ ≤ (t (d i) : ℝ) * 0.000003 := ((div_lt_iff₀ (by norm_num)).mp h₁).le
      _ = 0.000003 * (t (d i) : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdm') (by norm_num)
  · have hpos : 0 < nu i - factor i := sub_pos.mpr (auxiliary_cap i)
    have hroom := (div_lt_iff₀ hpos).mp h₂
    refine lt_of_le_of_lt (aux_le_exp hdm hmM hb hbB (by norm_num : (0 : ℝ) ≤ 0.000003) hstep) ?_
    change factor i * _ < _
    linarith only [hroom]

end
end Six.BlockAux
end

section
/- Six/WalkLate.lean -/
/-!
# Consecutive powers for the final four blocks

Paper, lines 2560, 2749–2777 and 3246. We use the common harmonic spectrum
and the finite dimensions of the tensor summands. The input from counting
cycles is an upper bound on the sum of restricted multiplicities for each
of the disjoint copies.
-/

noncomputable section
namespace Six.WalkLate

open Finset Real Six.WalkPower Six.BlockNext

variable {m a v t s : ℕ} {β x L ρ n p ν : ℝ}

/-- The auxiliary level a=t+j in the final version of the power argument. -/
def level (β : ℝ) (m t : ℕ) : ℕ := t + ⌊((β + 0.000003) * t) / (m + 1)⌋₊

lemma rounding (ht : 10 ^ 24 ≤ (t : ℝ)) (hm : m < 131072)
    (hb : 0 ≤ β) (hB : β ≤ 0.0696) :
    t ≤ nextSize β m t ∧
    (m : ℝ) * ((nextSize β m t : ℝ) - t) ≤ 141 / 2000 * t ∧
    (level β m t : ℝ) ≤ 2 * t ∧
    (t : ℝ) / 50000000000 - 2 ≤ (level β m t : ℝ) - nextSize β m t := by
  have tp := Nat.cast_nonneg (α := ℝ) t
  have mp := Nat.cast_nonneg (α := ℝ) m
  have hM : (m : ℝ) + 1 ≤ 131072 := by exact_mod_cast (show m + 1 ≤ 131072 by omega)
  have np : 0 < (m : ℝ) + 1 := by positivity
  have lo : (1 + β / (m + 1)) * t ≤ (nextSize β m t : ℝ) := Nat.le_ceil _
  have up : (nextSize β m t : ℝ) < (1 + β / (m + 1)) * t + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have sep : (1 + β / (m + 1)) * t = (t : ℝ) + β * t / (m + 1) := by ring
  rw [sep] at lo up
  have before : (t : ℝ) ≤ nextSize β m t :=
    le_trans (le_add_of_nonneg_right (by positivity)) lo
  have hbt := mul_le_mul_of_nonneg_right hB tp
  have flo : (t : ℝ) + ((β + 0.000003) * t) / (m + 1) <
      (level β m t : ℝ) + 1 := by
    rw [level, Nat.cast_add, add_assoc]
    exact add_lt_add_right (Nat.lt_floor_add_one _) _
  have fup : (level β m t : ℝ) ≤ (t : ℝ) + ((β + 0.000003) * t) / (m + 1) := by
    rw [level, Nat.cast_add]
    exact add_le_add_right (Nat.floor_le (by positivity)) _
  refine ⟨Nat.cast_le.mp before, ?_, ?_, ?_⟩
  · have h : ((nextSize β m t : ℝ) - t - 1) * (m + 1) ≤ β * t :=
      (le_div_iff₀ np).mp (by linarith only [up])
    linarith only [h, hbt, before, hM, ht]
  · have d : ((β + 0.000003) * t) / (m + 1) ≤ (t : ℝ) := by
      rw [div_le_iff₀ np]
      linarith only [hbt, tp, mul_nonneg tp mp]
    linarith only [fup, d]
  · have d : β * t / (m + 1) + (t : ℝ) / 50000000000 ≤
        ((β + 0.000003) * t) / (m + 1) := by
      field_simp
      linarith only [hM]
    linarith only [up, d, flo]

/-- Make the error term in line 1687 uniform over all 131071 steps. -/
lemma highError (ht : 10 ^ 24 ≤ (t : ℝ)) (hL : 10 ^ 15 ≤ L)
    (ha : 0 < a) (hA : (a : ℝ) ≤ 2 * t)
    (hgap : (t : ℝ) / 50000000000 - 2 ≤ (a : ℝ) - v) :
    exp (-(((a : ℝ) - v) * t / (4 * a))) * (144 * exp (2 * a / L)) ≤ 1 / 1048576 := by
  have lp : 0 < L := by linarith only [hL]
  have h₁ : ((a : ℝ) - v) / 8 ≤ ((a : ℝ) - v) * t / (4 * a) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have d : 0 ≤ (a : ℝ) - v := by linarith only [ht, hgap]
    linarith only [mul_le_mul_of_nonneg_right hA d]
  have h₂ : 2 * (a : ℝ) / L ≤ 4 * (t : ℝ) / 10 ^ 15 := by
    rw [div_le_div_iff₀ lp (by norm_num)]
    linarith only [hA, mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) t)]
  let d := ((a : ℝ) - v) * t / (4 * a) - 2 * a / L
  have big : 150994944 ≤ d := by
    unfold d
    linarith only [h₁, h₂, ht, hgap]
  calc
    _ = 144 * exp (-d) := by
      unfold d
      rw [neg_sub, sub_eq_add_neg (2 * (a : ℝ) / L), exp_add]
      ring
    _ ≤ _ := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith only [big, add_one_le_exp d]


/-- The cycle-tail exponent in D_h for the final four rows. -/
def envelope (n ρ x p : ℝ) (a j h : ℕ) : ℝ :=
  1 + n ^ (ρ * j - 0.4995 * x * h) + p * n ^ ((a : ℝ) - 0.4995 * x * h)

lemma saving (ht : 10 ^ 24 ≤ (t : ℝ)) (hm : m < 131072)
    (hr : 0 ≤ ρ) (hR : ρ ≤ 0.808) (hx : 0.0147 ≤ x)
    (hb0 : 0 ≤ β) (hb : ρ * β ≤ 0.499 * x) :
    ρ * ((level β m t - t : ℕ) : ℝ) ≤
      0.4995 * x * ((level β m t / (m + 1) : ℕ) : ℝ) := by
  let a := level β m t
  let j := a - t
  let h := a / (m + 1)
  have tp := Nat.cast_nonneg (α := ℝ) t
  have xp : 0 ≤ x := by linarith only [hx]
  have mp : 0 < (m : ℝ) + 1 := by positivity
  have hM : (m : ℝ) + 1 ≤ 131072 := by exact_mod_cast (show m + 1 ≤ 131072 by omega)
  have ta : t ≤ a := Nat.le_add_right _ _
  have th : t ≤ (m + 1) * h + (m + 1) := by
    have e : (m+1) * h + a % (m+1) = a := Nat.div_add_mod a (m + 1)
    have f := Nat.mod_lt a (show 0 < m + 1 by omega)
    omega
  have th' : (t : ℝ) ≤ (m + 1 : ℝ) * h + (m + 1 : ℝ) := by exact_mod_cast th
  have lo : 9999 / 10000 * (t : ℝ) ≤ (m + 1 : ℝ) * h := by
    linarith only [ht, th', hM]
  have ub : (j : ℝ) * (m + 1 : ℝ) ≤ (β + 0.000003) * t := by
    apply (le_div_iff₀ mp).mp
    simp only [j, a, level, Nat.add_sub_cancel_left]
    exact Nat.floor_le (by positivity)
  have hcoef : ρ * (β + 0.000003) ≤ 0.4992 * x := by
    linarith only [hb, hx, hR]
  apply le_of_mul_le_mul_right _ mp
  change ρ * (j : ℝ) * _ ≤ 0.4995 * x * (h : ℝ) * _
  linarith only [mul_le_mul_of_nonneg_left ub hr, mul_le_mul_of_nonneg_left lo xp,
    mul_le_mul_of_nonneg_right hcoef tp, mul_nonneg xp tp]

/-- Evaluate D at the actual auxiliary size and h₀. -/
lemma envelope_le_three (ht : 10 ^ 24 ≤ (t : ℝ)) (hm : m < 131072)
    (hn : 1 ≤ n) (hr : 0 ≤ ρ) (hR : ρ ≤ 0.808) (hx : 0.0147 ≤ x)
    (hb0 : 0 ≤ β) (hb : ρ * β ≤ 0.499 * x)
    (ha : (level β m t : ℝ) ≤ ν * s)
    (hp : p ≤ n ^ (-(ν * (s : ℝ)))) :
    envelope n ρ x p (level β m t) (level β m t - t)
      (level β m t / (m + 1)) ≤ 3 := by
  have xp : 0 ≤ x := by linarith only [hx]
  have np : 0 < n := by linarith only [hn]
  have fst := Real.rpow_le_one_of_one_le_of_nonpos hn
    (sub_nonpos.mpr (saving ht hm hr hR hx hb0 hb))
  have snd : p * n ^ ((level β m t : ℝ) -
      0.4995 * x * ((level β m t / (m + 1) : ℕ) : ℝ)) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    rw [← Real.rpow_add np]
    apply Real.rpow_le_one_of_one_le_of_nonpos hn
    linarith only [ha, Nat.cast_nonneg (α := ℝ) s, mul_nonneg xp
      (Nat.cast_nonneg (α := ℝ) (level β m t / (m + 1)))]
  unfold envelope
  linarith only [fst,snd]



/-- Finite data from the restriction to m+1 disjoint copies. T is the
ordinary trace and Z bounds the mean twisted trace for each copy.
The number P/d of constituents is counted with multiplicity. -/
structure SquareData (m : ℕ) (T Z : ℝ) where
  count : ℕ
  weight : Fin count → ℝ
  dim : Fin count → Fin (m+1) → ℕ
  nonneg : ∀ i, 0 ≤ weight i
  pos : ∀ i f, 0 < dim i f
  trace_eq : T = ∑ i, weight i ^ (m+1) * (∏ j, (dim i j : ℝ))
  restricted : ∀ f, ∑ i, weight i ^ m * ((∏ j, (dim i j : ℝ)) / dim i f) ≤ Z

lemma SquareData.bound {T Z : ℝ} (hm : 1 ≤ m) (data : SquareData m T Z) :
    T ≤ Z ^ (1 + 1 / (m : ℝ)) := by
  rw [data.trace_eq]
  exact squareAverage hm data.weight (fun i j => (data.dim i j : ℝ)) data.nonneg
    (fun i j => Nat.cast_pos.mpr (data.pos i j)) data.restricted

def twistBound (n ρ x p L β : ℝ) (m t : ℕ) : ℝ :=
  4 * exp (level β m t / L) * envelope n ρ x p (level β m t)
    (level β m t - t) (level β m t / (m + 1))

/-- Conversion of the mean twisted trace into the auxiliary ordinary trace,
paper, lines 1681–1684, with the constants from lines 2560 and 3246. -/
theorem auxiliary {T : ℝ} (ht : 10 ^ 24 ≤ (t : ℝ)) (hl : 0 ≤ L)
    (hm : 1 ≤ m) (hM : m < 131072)
    (hn : 1 ≤ n) (hr : 0 ≤ ρ) (hR : ρ ≤ 0.808) (hx : 0.0147 ≤ x)
    (hb0 : 0 ≤ β) (hb : ρ * β ≤ 0.499 * x)
    (ha : (level β m t : ℝ) ≤ ν * s)
    (hp : p ≤ n ^ (-(ν * (s : ℝ))))
    (data : SquareData m T (twistBound n ρ x p L β m t)) :
    T ≤ 144 * exp (2 * level β m t / L) := by
  have ub : twistBound n ρ x p L β m t ≤ 12 * exp (level β m t / L) := by
    unfold twistBound
    have h := envelope_le_three ht hM hn hr hR hx hb0 hb ha hp
    apply (mul_le_mul_of_nonneg_left h (by positivity :
      0 ≤ 4 * exp (level β m t / L))).trans_eq
    ring
  have nn : 0 ≤ twistBound n ρ x p L β m t := by
    apply le_trans _ (data.restricted 0)
    exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg (data.nonneg i) _) (by positivity)
  exact (data.bound hm).trans (squareCost hm hl nn ub)

variable {ι : Type*} [Fintype ι] {lev : ι → ℕ} {eig : ι → ℝ}

/-- The improvement persists uniformly up to the largest power in the four rows. -/
theorem powerStep (hlev : ∀ i, 1 ≤ lev i) (heig : ∀ i, 0 ≤ eig i)
    (ht : 10 ^ 24 ≤ (t : ℝ)) (hL : 10 ^ 15 ≤ L)
    (hm : 1 ≤ m) (hM : m < 131072) (hb : 0 ≤ β) (hB : β ≤ 0.0696)
    (hold : trace lev eig t m ≤ 3 / 2)
    (haux : trace lev eig (level β m t) (m+1) ≤ 144 * exp (2 * level β m t / L)) :
    trace lev eig (nextSize β m t) (m+1) ≤ 3 / 2 - 1 / 524288 := by
  obtain ⟨htv, step, hA, gap⟩ := rounding ht hM hb hB
  have hva : nextSize β m t ≤ level β m t := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [gap, ht]
  have ht' : 0 < t := (Nat.cast_pos (α := ℝ)).mp (by linarith only [ht])
  have ha := ht'.trans_le (htv.trans hva)
  have short := shorten hlev heig hm hM.le htv hva ha step hold
  rw [Nat.cast_ofNat] at short
  have err := highError ht hL ha hA gap
  have const : exp (-(1 / 131072)) ≤ 131072 / 131073 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp (1 / 131072)]
  have small := (mul_le_mul_of_nonneg_left haux
    (exp_pos (-(((level β m t : ℝ) - nextSize β m t) * t / (4 * level β m t)))).le).trans err
  linarith only [short, const, small]


/-- The walk cap in each of the four rows, paper, lines 2749–2755. -/
def rate (i : Fin 4) (x ρ : ℝ) : ℝ := min (0.499 * x / ρ) (B i)

/-- Lines 2767–2777 and 3246. From the initial trace, the identity atom
and the multiplicity bounds obtained by counting cycles, derive the trace
throughout the block. Only powers after the starting exponent have a margin. -/
theorem powerBlock (i : Fin 4) (hlev : ∀ j, 1 ≤ lev j) (heig : ∀ j, 0 ≤ eig j)
    (sizes : ℕ → ℕ) (atom : ℕ → ℝ)
    (hn : 1 ≤ n) (hr : 0 < ρ) (hR : ρ ≤ 0.808) (hx : 0.0147 ≤ x)
    (hβ : β = rate i x ρ)
    (ht : 10 ^ 24 ≤ (sizes (d i) : ℝ)) (hL : 10 ^ 15 ≤ L)
    (hcut : Six.BlockAux.cutoff ≤ sizes (d i))
    (hs : ∀ r : ℕ, d i ≤ r → r < M i → sizes (r+1) = nextSize β r (sizes r))
    (hinit : trace lev eig (sizes (d i)) (d i) ≤ 3 / 2)
    (hatom : ∀ r : ℕ, d i ≤ r → r < M i → atom r ≤ n ^ (-(nu i * (sizes (d i) : ℝ))))
    (hdata : ∀ r : ℕ, d i ≤ r → r < M i → trace lev eig (sizes r) r ≤ 3 / 2 →
      Nonempty (SquareData r (trace lev eig (level β r (sizes r)) (r+1))
        (twistBound n ρ x (atom r) L β r (sizes r))))
    (hm : d i ≤ m) (hM : m ≤ M i) :
    trace lev eig (sizes m) m ≤ 3 / 2 ∧
    (d i < m → trace lev eig (sizes m) m ≤ 3 / 2 - 1 / 524288) := by
  have xp : 0 < x := by linarith only [hx]
  have hb : 0 ≤ β := by
    rw [hβ, rate]
    exact le_min (by positivity) (B_pos i).le
  have cap : β ≤ B i := by rw [hβ, rate]; exact min_le_right _ _
  have hB : β ≤ 0.0696 := cap.trans (by fin_cases i <;> norm_num [B])
  have ratebound : ρ * β ≤ 0.499 * x := by
    rw [mul_comm, ← le_div_iff₀ hr, hβ, rate]
    exact min_le_left _ _
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hinit, fun h => (lt_irrefl _ h).elim⟩
  | succ r hr' ih =>
    have old := (ih (by omega)).1
    have low : 1 ≤ r := (d_pos i).trans_le hr'
    have high : r < 131072 := Nat.lt_of_lt_of_le hM (M_le i)
    have large : 10 ^ 24 ≤ (sizes r : ℝ) := by
      have mono := Six.BlockRound.block_mono_ceil (t := sizes) hr' hb
        (fun j hj hj' => hs j hj (hj'.trans hM))
      exact ht.trans (Nat.cast_le.mpr mono)
    have fit : (level β r (sizes r) : ℝ) < nu i * (sizes (d i) : ℝ) :=
      (Six.BlockAux.aux_bounds i (t := sizes) hb cap hcut hs hr' hM).2
    obtain ⟨data⟩ := hdata r hr' hM old
    have aux := auxiliary large (by linarith only [hL] : 0 ≤ L) low high hn hr.le hR hx hb
      ratebound fit.le (hatom r hr' hM) data
    have step := powerStep hlev heig large hL low high hb hB old aux
    rw [hs r hr' hM]
    exact ⟨step.trans (by norm_num), fun _ => step⟩

end Six.WalkLate
end
end

section
/- Six/WalkMean.lean -/
/-!
# Induction on the means of twisted traces

Paper, lines 1663–1679. We use the exponents .4998 and .4995 from the
final walk (lines 2560 and 3246). The induction inputs are the small-cycle
deletion bound, the weighted cycle-count estimate, and the reduction to
pairs of smaller matching means.
-/

noncomputable section
namespace Six.WalkMean

open Finset Real Six.WalkLate

variable {n L ρ x p : ℝ} {a j h k b : ℕ}

lemma envelope_nonneg (hn : 1 ≤ n) (hp : 0 ≤ p) :
    0 ≤ envelope n ρ x p a j h := by
  have np : 0 < n := by linarith
  unfold envelope
  positivity

/-- The low-cycle part after deleting the h places. -/
lemma deleted (hn : 1 ≤ n) (hp : 0 ≤ p) (hr : 0.4995 * x ≤ ρ)
    (hx : 0.4995 * x ≤ 1) :
    3 / 2 * n ^ (ρ * ((j - h : ℕ) : ℝ)) + p * n ^ ((a : ℝ) - h) ≤
      2 * envelope n ρ x p a j h := by
  have np : 0 < n := by linarith only [hn]
  have growth : n ^ (ρ * ((j - h : ℕ) : ℝ)) ≤ 1 + n ^ (ρ * j - 0.4995 * x * h) := by
    rcases le_total h j with hj | hj
    · rw [Nat.cast_sub hj]
      apply le_add_of_nonneg_of_le zero_le_one
      apply Real.rpow_le_rpow_of_exponent_le hn
      linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) h)]
    · rw [Nat.sub_eq_zero_of_le hj, Nat.cast_zero, mul_zero, Real.rpow_zero]
      exact le_add_of_nonneg_right (by positivity)
  have atom : p * n ^ ((a : ℝ) - h) ≤ p * n ^ ((a : ℝ) - 0.4995 * x * h) := by
    apply mul_le_mul_of_nonneg_left _ hp
    apply Real.rpow_le_rpow_of_exponent_le hn
    linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) h)]
  unfold envelope
  linarith only [growth, atom, show 0 ≤ n ^ (ρ * ((j - h : ℕ) : ℝ)) by positivity,
    show 0 ≤ p * n ^ ((a : ℝ) - h) by positivity]

/-- Removing b places up to the parity correction costs a factor
n^(.4995 x (b+1)) in D. -/
lemma envelope_shift (hn : 1 ≤ n) (hp : 0 ≤ p) (hx : 0 ≤ x) (hk : h ≤ k + (b+1)) :
    envelope n ρ x p a j k ≤
      n ^ (0.4995 * x * ((b : ℝ) + 1)) * envelope n ρ x p a j h := by
  have np : 0 < n := by linarith only [hn]
  have hk' : (h : ℝ) ≤ k + ((b : ℝ) + 1) := by exact_mod_cast hk
  have le (c : ℝ) : n ^ (c - 0.4995 * x * k) ≤
      n ^ (0.4995 * x * ((b : ℝ) + 1)) * n ^ (c - 0.4995 * x * h) := by
    rw [← Real.rpow_add np]
    apply Real.rpow_le_rpow_of_exponent_le hn
    linarith only [mul_le_mul_of_nonneg_left hk' hx]
  unfold envelope
  rw [mul_add, mul_add, mul_one, mul_left_comm _ p]
  exact add_le_add (add_le_add (Real.one_le_rpow hn (by positivity)) (le _))
    (mul_le_mul_of_nonneg_left (le _) hp)

/-- The loss at each cycle count is summable with a uniform numerical margin. -/
lemma tailWeight (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hx : 0.0147 ≤ x)
    (hb : 2000 ≤ b) :
    n ^ (-0.4998 * x * b) * n ^ (0.4995 * x * ((b : ℝ) + 1)) ≤
      (1 / 2 : ℝ) ^ b / 4 := by
  have np : 0 < n := by linarith only [hn]
  have bp : (2000 : ℝ) ≤ b := by exact_mod_cast hb
  have lp : 0 ≤ log n := Real.log_nonneg hn
  have d : (-0.4998 * x * b) + 0.4995 * x * ((b : ℝ) + 1) ≤
      -0.0000003 * ((b : ℝ) + 2) := by
    linarith only [bp, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr bp), hx]
  have le : log n * ((-0.4998 * x * b) + 0.4995 * x * ((b : ℝ) + 1)) ≤
      -(((b : ℝ) + 2) * log 2) := by
    have bp' : 0 ≤ (b : ℝ) + 2 := by positivity
    linarith only [mul_le_mul_of_nonneg_left d lp, mul_le_mul_of_nonneg_left hl bp',
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le bp', bp']
  rw [← Real.rpow_add np, Real.rpow_def_of_pos np]
  apply (Real.exp_le_exp.mpr le).trans_eq
  rw [exp_neg, add_mul, exp_add, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2),
    two_mul, exp_add, exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]
  ring


/-- The two smaller matching indices can depend on the cycle count b. -/
structure Split (n L ρ x p : ℝ) (a j h : ℕ) (W : ℕ → ℝ) (T : ℝ) where
  tail : Finset ℕ
  heavy : ∀ b ∈ tail, (a : ℝ) / L ^ 2 ≤ b
  left : ℕ → ℕ
  right : ℕ → ℕ
  hleft : ∀ b ∈ tail, Even (left b) ∧ left b < h ∧ h ≤ left b + (b+1)
  hright : ∀ b ∈ tail, Even (right b) ∧ right b < h ∧ h ≤ right b + (b+1)
  bound : T ≤ exp (a / L) *
      (3 / 2 * n ^ (ρ * ((j - h : ℕ) : ℝ)) + p * n ^ ((a : ℝ) - h)) +
      ∑ b ∈ tail, n ^ (-0.4998 * x * b) * √(W (left b) * W (right b))

variable {W : ℕ → ℝ} {T : ℝ}

def target (n L ρ x p : ℝ) (a j h : ℕ) :=
  4 * exp (a / L) * envelope n ρ x p a j h

/-- One induction step, valid both for products of perfect matchings and
for the square of a uniform permutation. -/
theorem step (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hL : 0 < L)
    (hx : 0.0147 ≤ x) (hr : 0.4995 * x ≤ ρ) (h1 : 0.4995 * x ≤ 1)
    (hp : 0 ≤ p) (ha : 2000 * L ^ 2 ≤ (a : ℝ)) (hw : ∀ i, 0 ≤ W i)
    (split : Split n L ρ x p a j h W T)
    (prev : ∀ k, k < h → Even k → W k ≤ target n L ρ x p a j k) :
    T ≤ target n L ρ x p a j h := by
  let C := target n L ρ x p a j h
  have xp : 0 ≤ x := by linarith only [hx]
  have np : 0 < n := by linarith only [hn]
  have cp : 0 ≤ C := mul_nonneg (by positivity) (envelope_nonneg hn hp)
  have shrink (k b : ℕ) (hk : Even k ∧ k < h ∧ h ≤ k + (b + 1)) :
      W k ≤ n ^ (0.4995 * x * ((b : ℝ) + 1)) * C := by
    apply (prev _ hk.2.1 hk.1).trans
    apply (mul_le_mul_of_nonneg_left (envelope_shift (a := a) (j := j) (ρ := ρ)
        hn hp xp hk.2.2) (show 0 ≤ 4 * exp (a / L) by positivity)).trans_eq
    unfold C target
    ring
  have piece (b : ℕ) (hb : b ∈ split.tail) :
      n ^ (-0.4998 * x * b) * √(W (split.left b) * W (split.right b)) ≤
        (1 / 2 : ℝ) ^ b * (C / 4) := by
    have large : 2000 ≤ b := (Nat.cast_le (α := ℝ)).mp (by
      rw [Nat.cast_ofNat]
      exact ((le_div_iff₀ (by positivity)).mpr ha).trans (split.heavy b hb))
    have geom : √(W (split.left b) * W (split.right b)) ≤
        n ^ (0.4995 * x * ((b : ℝ) + 1)) * C := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      rw [pow_two]
      exact mul_le_mul (shrink _ _ (split.hleft b hb)) (shrink _ _ (split.hright b hb))
        (hw _) (by positivity)
    apply (mul_le_mul_of_nonneg_left geom (by positivity :
      0 ≤ n ^ (-0.4998 * x * b))).trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (tailWeight hn hl hx large) cp).trans_eq (by ring)
  have series : ∑ b ∈ split.tail, (1 / 2 : ℝ) ^ b ≤ 2 :=
    (summable_geometric_two.sum_le_tsum split.tail (fun _ _ => by positivity)).trans_eq
      tsum_geometric_two
  apply split.bound.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (deleted hn hp hr h1)
    (exp_pos (a / L)).le) (sum_le_sum piece)).trans
  rw [← sum_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right series
    (show 0 ≤ C / 4 by positivity))).trans_eq
  unfold C target
  ring

/-- Strong induction for the matching means, followed by the uniform square. -/
theorem squareMean (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hL : 0 < L)
    (hx : 0.0147 ≤ x) (hr : 0.4995 * x ≤ ρ) (h1 : 0.4995 * x ≤ 1)
    (hp : 0 ≤ p) (ha : 2000 * L ^ 2 ≤ (a : ℝ)) (hw : ∀ i, 0 ≤ W i)
    (matchings : ∀ k, k < h → Even k → Nonempty (Split n L ρ x p a j k W (W k)))
    (squares : Split n L ρ x p a j h W T) :
    T ≤ target n L ρ x p a j h := by
  apply step hn hl hL hx hr h1 hp ha hw squares
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro kh even
    obtain ⟨sp⟩ := matchings k kh even
    exact step hn hl hL hx hr h1 hp ha hw sp
      (fun i hi ei => ih i hi (hi.trans kh) ei)


/-- The small tail cutoff used above follows from the logarithmic range. -/
lemma manyPlaces {s : ℕ} (hL : 10 ^ 15 ≤ L) (hx : 0.0147 ≤ x)
    (hs : 0 < s) (hlog : x * L ≤ log s) :
    2000 * L ^ 2 ≤ (s : ℝ) := by
  have lp : 0 < L := by linarith only [hL]
  have sp : 0 < (s : ℝ) := by positivity
  have lb := (mul_le_mul_of_nonneg_right hx lp.le).trans hlog
  have g := Real.pow_div_factorial_le_exp (0.0147 * L) (by positivity) 3
  have h := g.trans (Real.exp_le_exp.mpr lb)
  rw [Real.exp_log sp] at h
  norm_num [Nat.factorial] at h
  linarith only [h, mul_le_mul_of_nonneg_right hL (sq_nonneg L), sq_nonneg L]

/-- Information from the two cycle distributions and the decomposition
over disjoint copies. No upper bound on a matching mean is assumed. -/
structure CycleData (n L ρ x p β : ℝ) (m t : ℕ) (T : ℝ) where
  W : ℕ → ℝ
  Z : ℝ
  nonneg : ∀ k, 0 ≤ W k
  matching : ∀ k, k < level β m t / (m+1) → Even k →
    Nonempty (Split n L ρ x p (level β m t) (level β m t - t) k W (W k))
  squares : Split n L ρ x p (level β m t) (level β m t - t)
    (level β m t / (m+1)) W Z
  tensor : SquareData m T Z

lemma CycleData.toSquare {β : ℝ} {m t : ℕ}
    (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hL : 0 < L)
    (hx : 0.0147 ≤ x) (hr : 0.4995 * x ≤ ρ) (h1 : 0.4995 * x ≤ 1)
    (hp : 0 ≤ p) (ha : 2000 * L ^ 2 ≤ (t : ℝ))
    (data : CycleData n L ρ x p β m t T) :
    Nonempty (SquareData m T (twistBound n ρ x p L β m t)) := by
  have fit : 2000 * L ^ 2 ≤ (level β m t : ℝ) :=
    ha.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have z := squareMean hn hl hL hx hr h1 hp fit data.nonneg data.matching data.squares
  exact ⟨{ data.tensor with restricted := fun f => (data.tensor.restricted f).trans z }⟩

open Six.BlockNext Six.WalkPower

/-- All four rows of lines 2749–2777 and 3246. The cycle data are only
needed after the preceding power has met its trace bound. -/
theorem powerBlock {ι : Type*} [Fintype ι] {lev : ι → ℕ} {eig : ι → ℝ}
    {β : ℝ} {m : ℕ} (i : Fin 4) (hlev : ∀ j, 1 ≤ lev j) (heig : ∀ j, 0 ≤ eig j)
    (sizes : ℕ → ℕ) (atom : ℕ → ℝ)
    (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hr : 0.4995 * x ≤ ρ) (hR : ρ ≤ 0.808)
    (hx : 0.0147 ≤ x) (hlog : x * log n ≤ log (sizes (d i)))
    (hβ : β = rate i x ρ)
    (ht : 10 ^ 24 ≤ (sizes (d i) : ℝ)) (hcut : Six.BlockAux.cutoff ≤ sizes (d i))
    (hs : ∀ r : ℕ, d i ≤ r → r < M i → sizes (r+1) = nextSize β r (sizes r))
    (hinit : trace lev eig (sizes (d i)) (d i) ≤ 3 / 2)
    (hatom : ∀ r : ℕ, d i ≤ r → r < M i →
      0 ≤ atom r ∧ atom r ≤ n ^ (-(nu i * (sizes (d i) : ℝ))))
    (hdata : ∀ r : ℕ, d i ≤ r → r < M i → trace lev eig (sizes r) r ≤ 3 / 2 →
      Nonempty (CycleData n (log n) ρ x (atom r) β r (sizes r)
        (trace lev eig (level β r (sizes r)) (r+1))))
    (hm : d i ≤ m) (hM : m ≤ M i) :
    trace lev eig (sizes m) m ≤ 3 / 2 ∧
    (d i < m → trace lev eig (sizes m) m ≤ 3 / 2 - 1 / 524288) := by
  have rp : 0 < ρ := by linarith only [hr, hx]
  refine Six.WalkLate.powerBlock i hlev heig sizes atom hn rp hR hx hβ ht hl hcut hs hinit
    (fun r hr₀ hr₁ => (hatom r hr₀ hr₁).2) ?_ hm hM
  intro r lo hi old
  obtain ⟨data⟩ := hdata r lo hi old
  have xp : 0 < x := by linarith only [hx]
  have hb : 0 ≤ β := by
    rw [hβ, rate]
    exact le_min (by positivity) (B_pos i).le
  have mono := Six.BlockRound.block_mono_ceil (t := sizes) lo hb
    (fun j hj hj' => hs j hj (hj'.trans hi))
  have s0 : 0 < sizes (d i) := (Nat.cast_pos (α := ℝ)).mp (by linarith only [ht])
  have fit := (manyPlaces hl hx s0 hlog).trans (Nat.cast_le (α := ℝ) |>.mpr mono)
  exact data.toSquare hn hl (by linarith only [hl]) hx hr (by linarith only [hr, hR])
    (hatom r lo hi).1 fit


/-- An explicit version of the logarithmic loss absorbed in line 1667. -/
lemma logLoss (hl : 10 ^ 15 ≤ L) (hx : 0.0147 ≤ x) :
    6 * log L + 4 ≤ 0.0002 * x * L := by
  have lp : 0 < L := by linarith only [hl]
  have z := Real.log_le_sub_one_of_pos (show 0 < L / 10 ^ 8 by positivity)
  rw [Real.log_div lp.ne' (by norm_num), Real.log_pow, Nat.cast_ofNat] at z
  linarith only [z, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10), hl, mul_le_mul_of_nonneg_right hx lp.le]

/-- Line 1665 with the final exponent from line 2560. The input is the
generating function bound on the number of cycles, before charging the
factorisation cost. -/
theorem weightedTail {s : Finset ℕ} {q : ℕ → ℝ}
    (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hx : 0.0147 ≤ x)
    (ha : 0 < a) (hlog : x * log n ≤ log (a : ℝ))
    (hh : log ((h : ℝ) + 1) ≤ 2 * log n)
    (hq : ∀ i ∈ s, 0 ≤ q i)
    (mgf : ∑ i ∈ s, q i * ((a : ℝ) / (log n)^4) ^ ((i : ℝ) / 2) ≤
      ((h : ℝ) + 1) ^ ((a : ℝ) / (log n)^4))
    (hb : b ∈ s) (heavy : (a : ℝ) / (log n)^2 ≤ b) :
    q b * exp (2 * b * log (exp 1 * a / b)) ≤ n ^ (-0.4998 * x * b) := by
  have np : 0 < n := by linarith only [hn]
  have lp : 0 < log n := by linarith only [hl]
  have ap : 0 < (a : ℝ) := by positivity
  have bp : 0 < (b : ℝ) := (show 0 < (a : ℝ) / (log n)^2 by positivity).trans_le heavy
  let u := (a : ℝ) / (log n)^4
  have up : 0 < u := by unfold u; positivity
  have point : q b * u ^ ((b : ℝ) / 2) ≤ ((h : ℝ) + 1) ^ u :=
    (single_le_sum (f := fun i => q i * u ^ ((i : ℝ) / 2))
      (fun i hi => mul_nonneg (hq i hi) (by positivity)) hb).trans mgf
  have bare : q b ≤ exp (log ((h : ℝ) + 1) * u - log u * ((b : ℝ) / 2)) := by
    rw [Real.exp_sub, le_div_iff₀ (exp_pos _)]
    rw [Real.rpow_def_of_pos up, Real.rpow_def_of_pos (by positivity :
      0 < (h : ℝ) + 1)] at point
    exact point
  have hab : (a : ℝ) ≤ b * (log n)^2 := (div_le_iff₀ (by positivity)).mp heavy
  have fac : log (exp 1 * a / b) ≤ 1 + 2 * log (log n) := by
    have qle : exp 1 * a / b ≤ exp 1 * (log n)^2 := by
      rw [div_le_iff₀ bp]
      linarith only [mul_le_mul_of_nonneg_left hab (exp_pos 1).le]
    apply (Real.log_le_log (by positivity) qle).trans_eq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
      Nat.cast_ofNat]
  have first : log ((h : ℝ) + 1) * u ≤ 2 * b := by
    apply (mul_le_mul_of_nonneg_right hh up.le).trans
    unfold u
    field_simp
    have lp1 : 1 ≤ log n := by linarith only [hl]
    linarith only [hab, mul_le_mul_of_nonneg_left lp1
      (show 0 ≤ (b : ℝ) * (log n)^2 by positivity)]
  have lu : x * log n - 4 * log (log n) ≤ log u := by
    unfold u
    rw [Real.log_div ap.ne' (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith only [hlog]
  apply (mul_le_mul_of_nonneg_right bare (exp_pos _).le).trans
  rw [← exp_add, Real.rpow_def_of_pos np, Real.exp_le_exp]
  linarith only [first, mul_le_mul_of_nonneg_left fac bp.le,
    mul_le_mul_of_nonneg_left lu bp.le, mul_le_mul_of_nonneg_left (logLoss hl hx) bp.le]


/-- Product estimate for both cycle generating functions (lines 1658–1663).
The successive denominators are 1,3,5,… for matchings and 1,2,3,… for
ordinary permutations. -/
theorem generatingProduct {u : ℝ} (hu : 1 ≤ u) (D : ℕ → ℝ) (r : ℕ)
    (hD : ∀ i < r, (i : ℝ) + 1 ≤ D i) :
    ∏ i ∈ range r, (1 + (u - 1) / D i) ≤ ((r : ℝ) + 1) ^ u := by
  induction r with
  | zero => simp
  | succ r ih =>
    have dr := hD r (Nat.lt_succ_self r)
    have dp : 0 < D r := lt_of_lt_of_le (by positivity) dr
    have z : 0 ≤ u - 1 := sub_nonneg.mpr hu
    have inc : 1 + (u - 1) / D r ≤ (1 + 1 / ((r : ℝ) + 1)) ^ u := by
      apply le_trans _ (one_add_mul_self_le_rpow_one_add
        (show -1 ≤ 1 / ((r : ℝ) + 1) by linarith only
          [show 0 ≤ 1 / ((r : ℝ) + 1) by positivity]) hu)
      apply add_le_add_right
      rw [← mul_div_assoc, mul_one]
      exact div_le_div₀ (by linarith only [hu]) (show u - 1 ≤ u by linarith only)
        (by positivity) dr
    rw [prod_range_succ]
    apply (mul_le_mul (ih (fun i hi => hD i (Nat.lt_succ_of_lt hi))) inc
      (by positivity) (by positivity)).trans_eq
    rw [← Real.mul_rpow (by positivity) (by positivity), Nat.cast_succ]
    congr 1
    rw [mul_add, mul_one, mul_one_div, div_self (by positivity)]


/-- Finite inputs before estimating the sum over cycle counts. The function
q gives the mass with b cycles and val the conditional twisted trace. -/
structure Counts (n L ρ x p : ℝ) (a j h : ℕ) (W : ℕ → ℝ) (T : ℝ) where
  support : Finset ℕ
  q : ℕ → ℝ
  val : ℕ → ℝ
  qnonneg : ∀ b ∈ support, 0 ≤ q b
  mass : ∑ b ∈ support, q b = 1
  total : T = ∑ b ∈ support, q b * val b
  trials : ℕ
  D : ℕ → ℝ
  length : trials ≤ h
  denominator : ∀ i < trials, (i : ℝ) + 1 ≤ D i
  generating : ∀ u : ℝ, 1 ≤ u →
    ∑ b ∈ support, q b * u ^ ((b : ℝ) / 2) ≤
      ∏ i ∈ range trials, (1 + (u - 1) / D i)
  small : ∀ b ∈ support, (b : ℝ) < a / L ^ 2 →
    val b ≤ n ^ (b : ℝ) *
      (3 / 2 * n ^ (ρ * ((j - h : ℕ) : ℝ)) + p * n ^ ((a : ℝ) - h))
  left : ℕ → ℕ
  right : ℕ → ℕ
  hleft : ∀ b ∈ support, (a : ℝ) / L ^ 2 ≤ b →
    Even (left b) ∧ left b < h ∧ h ≤ left b + (b+1)
  hright : ∀ b ∈ support, (a : ℝ) / L ^ 2 ≤ b →
    Even (right b) ∧ right b < h ∧ h ≤ right b + (b+1)
  pair : ∀ b ∈ support, (a : ℝ) / L ^ 2 ≤ b →
    val b ≤ exp (2 * b * log (exp 1 * a / b)) * √(W (left b) * W (right b))

/-- From the deletion and factorisation bounds for each cycle count,
obtain the recurrence used in the strong induction. -/
theorem Counts.split (hn : 1 ≤ n) (hl : 10 ^ 15 ≤ log n) (hx : 0.0147 ≤ x)
    (hp : 0 ≤ p) (ha : (log n)^4 ≤ (a : ℝ))
    (hlog : x * log n ≤ log (a : ℝ)) (hh : log ((h : ℝ) + 1) ≤ 2 * log n)
    (c : Counts n (log n) ρ x p a j h W T) :
    Nonempty (Split n (log n) ρ x p a j h W T) := by
  have np : 0 < n := by linarith only [hn]
  have lp : 0 < log n := by linarith only [hl]
  let u := (a : ℝ) / (log n)^4
  have up : 1 ≤ u := (one_le_div (by positivity)).mpr ha
  have ap : 0 < a := (Nat.cast_pos (α := ℝ)).mp
    (lt_of_lt_of_le (by positivity) ha)
  have mgf : ∑ b ∈ c.support, c.q b * u ^ ((b : ℝ) / 2) ≤ ((h : ℝ) + 1) ^ u := by
    apply (c.generating u up).trans
    apply (generatingProduct up c.D c.trials c.denominator).trans
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_left (Nat.cast_le.mpr c.length) _) (by linarith only [up])
  let tail := c.support.filter fun b : ℕ => (a : ℝ) / (log n)^2 ≤ b
  have mem (b : ℕ) (hb : b ∈ tail) : b ∈ c.support ∧ (a : ℝ) / (log n)^2 ≤ b :=
    mem_filter.mp hb
  refine ⟨⟨tail, fun b hb => (mem b hb).2, c.left, c.right,
    fun b hb => c.hleft b (mem b hb).1 (mem b hb).2,
    fun b hb => c.hright b (mem b hb).1 (mem b hb).2, ?_⟩⟩
  let C := 3 / 2 * n ^ (ρ * ((j - h : ℕ) : ℝ)) + p * n ^ ((a : ℝ) - h)
  have cp : 0 ≤ C := by unfold C; positivity
  let low := c.support.filter fun b : ℕ => ¬ (a : ℝ) / (log n)^2 ≤ b
  have small : ∑ b ∈ low, c.q b * c.val b ≤ exp (a / log n) * C := by
    have mass : ∑ b ∈ low, c.q b ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => c.qnonneg i hi)).trans_eq
        c.mass
    have each (b : ℕ) (hb : b ∈ low) : c.q b * c.val b ≤ c.q b * (exp (a / log n) * C) := by
      obtain ⟨hs,hb'⟩ := mem_filter.mp hb
      apply mul_le_mul_of_nonneg_left _ (c.qnonneg b hs)
      apply (c.small b hs (lt_of_not_ge hb')).trans
      apply mul_le_mul_of_nonneg_right _ cp
      rw [Real.rpow_def_of_pos np, Real.exp_le_exp, le_div_iff₀ lp]
      linarith only [(lt_div_iff₀ (show 0 < (log n)^2 by positivity)).mp (lt_of_not_ge hb')]
    apply (sum_le_sum each).trans
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) mass
  apply c.total.le.trans
  rw [← sum_filter_add_sum_filter_not c.support
    (fun b : ℕ => (a : ℝ) / (log n)^2 ≤ b), add_comm]
  apply add_le_add small
  apply sum_le_sum
  intro b hb
  obtain ⟨hs,hb'⟩ := mem b hb
  apply (mul_le_mul_of_nonneg_left (c.pair b hs hb') (c.qnonneg b hs)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weightedTail hn hl hx ap hlog hh c.qnonneg mgf hs hb')
    (Real.sqrt_nonneg _)

end Six.WalkMean
end
end

section
/- Six/WalkTraceLate.lean -/
/-!
# Tuple traces through a block of powers

Paper.tex, lines 1633–1643, 2749–2777 and 2800–2824. The identity atom
is estimated directly on the finite group. The harmonic trace formula
and the matching and square data remain explicit inputs.
-/

noncomputable section
namespace Six.WalkTraceLate
open Finset Real Six.WalkCondition Six.WalkOrbit Six.WalkPotential
open Six.BlockNext Six.WalkLate Six.WalkMean

variable {G : Type*} [Fintype G] [Group G] {μ : G → ℝ}

/-- The identity is a largest atom of the Gram walk. -/
theorem gram_max (μ : G → ℝ) (g : G) : gram μ g ≤ gram μ 1 := by
  have h : ∑ u, 2 * (μ u * μ (u * g)) ≤ ∑ u, (μ u ^ 2 + μ (u * g) ^ 2) := by
    refine sum_le_sum fun u _ => ?_
    linarith only [sq_nonneg (μ u - μ (u * g))]
  have hsum : (∑ u, μ (u * g) ^ 2) = ∑ u, μ u ^ 2 :=
    Equiv.sum_comp (Equiv.mulRight g) (fun u => μ u ^ 2)
  rw [← mul_sum, sum_add_distrib, hsum] at h
  unfold gram
  simp only [mul_one, ← sq]
  linarith only [h]

variable [DecidableEq G]

/-- The atom estimate is available simultaneously at all positive powers. -/
theorem power_atom (hμ : IsLaw μ) {m : ℕ} (hm : 0 < m) (g : G) :
    0 ≤ power (gram μ) m g ∧ power (gram μ) m g ≤ gram μ 1 := by
  refine ⟨(power_law (gram_law hμ) m).1 _, ?_⟩
  cases m with
  | zero => exact (lt_irrefl 0 hm).elim
  | succ m => exact mix_cap (power_law (gram_law hμ) m) (gram_max μ) g

variable {n : ℕ} [∀ t : ℕ, MulAction G (Fin t ↪ Fin n)]

/-- Fixed-point trace on injective tuples at a specified power. -/
def F (n : ℕ) [∀ t : ℕ, MulAction G (Fin t ↪ Fin n)] (μ : G → ℝ) (t m : ℕ) : ℝ :=
  fixedTrace (Fin t ↪ Fin n) (power (gram μ) m)

/-- Harmonic levels and multiplicities for exactly the tuple actions used
in the proof. The auxiliary levels are those where square averaging is
applied. The spectrum is common to all the indicated actions. -/
structure Spectrum (n : ℕ) [∀ t : ℕ, MulAction G (Fin t ↪ Fin n)]
    (μ : G → ℝ) (i : Fin 4) (β : ℝ) (size : ℕ → ℕ) where
  count : ℕ
  lev : Fin count → ℕ
  eig : Fin count → ℝ
  positive : ∀ j, 1 ≤ lev j
  nonneg : ∀ j, 0 ≤ eig j
  principal : ∀ m, d i ≤ m → m ≤ M i →
    F n μ (size m) m = WalkPower.trace lev eig (size m) m
  auxiliary : ∀ m, d i ≤ m → m < M i →
    F n μ (level β m (size m)) (m+1) =
      WalkPower.trace lev eig (level β m (size m)) (m+1)

/-- The actual group law, a single initial trace and a single atom estimate
give all intermediate traces, conditional on the cycle and spectral data.
The uniform margin is available at every power strictly after d. -/
theorem block_traces {i : Fin 4} {x ρ β : ℝ} {size : ℕ → ℕ}
    (hμ : IsLaw μ) (hl : 10 ^ 15 ≤ log (n : ℝ))
    (hr : 0.4995 * x ≤ ρ) (hR : ρ ≤ 0.808)
    (hx : 0.0147 ≤ x) (hlog : x * log (n : ℝ) ≤ log (size (d i) : ℝ))
    (hβ : β = rate i x ρ)
    (hcut : BlockAux.cutoff ≤ size (d i))
    (hstep : ∀ m, d i ≤ m → m < M i → size (m+1) = WalkPower.nextSize β m (size m))
    (hinit : F n μ (size (d i)) (d i) ≤ 3 / 2)
    (hatom : gram μ 1 ≤ exp (-(nu i * (size (d i) * log (n : ℝ)))))
    (spec : Spectrum n μ i β size)
    (data : ∀ m, d i ≤ m → m < M i → F n μ (size m) m ≤ 3 / 2 →
      Nonempty (CycleData n (log n) ρ x (power (gram μ) m 1) β m (size m)
        (F n μ (level β m (size m)) (m+1)))) :
    ∀ m, d i ≤ m → m ≤ M i →
      F n μ (size m) m ≤ 3 / 2 ∧
      (d i < m → F n μ (size m) m ≤ 3 / 2 - 1 / 524288) := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, log_zero] at hl
    norm_num at hl
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have hs : 0 < size (d i) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, log_zero] at hlog
    exact (not_lt.mpr hlog) (mul_pos (by linarith only [hx]) (by linarith only [hl]))
  have ht : 10 ^ 24 ≤ (size (d i) : ℝ) := by
    have hl' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 15) hl 2
    linarith only [hl', manyPlaces hl hx hs hlog]
  have hmax : gram μ 1 ≤ (n : ℝ) ^ (-(nu i * (size (d i) : ℝ))) := by
    rw [Real.rpow_def_of_pos hn']
    exact hatom.trans_eq (by congr 1; ring)
  intro m hm hm'
  rw [spec.principal m hm hm']
  refine WalkMean.powerBlock i spec.positive spec.nonneg size
    (fun k => power (gram μ) k 1) hn hl hr hR hx hlog hβ ht hcut hstep ?_ ?_ ?_ hm hm'
  · rwa [← spec.principal _ le_rfl (d_lt_M i).le]
  · intro k hk _
    obtain ⟨h0, h1⟩ := power_atom hμ ((d_pos i).trans_le hk) 1
    exact ⟨h0, h1.trans hmax⟩
  · intro k hk hk' old
    rw [← spec.auxiliary _ hk hk']
    exact data k hk hk' ((spec.principal _ hk hk'.le).trans_le old)




/-- The distributions before any tail estimates are applied. -/
structure RawCycleData (n ρ x p β : ℝ) (m t : ℕ) (T : ℝ) where
  W : ℕ → ℝ
  Z : ℝ
  nonneg : ∀ k, 0 ≤ W k
  matching : ∀ k, k < level β m t / (m+1) → Even k →
    Nonempty (Counts n (log n) ρ x p (level β m t) (level β m t - t) k W (W k))
  squares : Counts n (log n) ρ x p (level β m t) (level β m t - t)
    (level β m t / (m+1)) W Z
  tensor : SquareData m T Z

/-- Growth of the tuple size makes the generating function parameter
at least one at every auxiliary level. -/
theorem log_fourth {N x a : ℝ} (hl : 10 ^ 15 ≤ log N) (hx : 0.0147 ≤ x)
    (ha : 0 < a) (hlog : x * log N ≤ log a) : (log N) ^ 4 ≤ a := by
  have hp : 0 < log N := by linarith only [hl]
  have he := Real.pow_div_factorial_le_exp (0.0147 * log N) (by positivity) 5
  have hu := he.trans (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right hx hp.le).trans hlog))
  rw [Real.exp_log ha] at hu
  norm_num [Nat.factorial] at hu
  linarith only [hu, mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (log N) ^ 4),
    show 0 ≤ (log N) ^ 4 by positivity]

theorem RawCycleData.bound {N ρ x p β T : ℝ} {m t : ℕ}
    (hl : 10 ^ 15 ≤ log N) (hn : 1 ≤ N) (hx : 0.0147 ≤ x)
    (hp : 0 ≤ p) (ht : 0 < t)
    (hlog : x * log N ≤ log (t : ℝ)) (ha : (level β m t : ℝ) ≤ N)
    (raw : RawCycleData N ρ x p β m t T) :
    Nonempty (CycleData N (log N) ρ x p β m t T) := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  have ht' : (t : ℝ) ≤ level β m t := by
    exact_mod_cast (show t ≤ level β m t from Nat.le_add_right _ _)
  have ht₀ : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have ha₀ := ht₀.trans_le ht'
  have ha₁ := hlog.trans (Real.log_le_log ht₀ ht')
  have ha₂ := log_fourth hl hx ha₀ ha₁
  have hh (k : ℕ) (hk : k ≤ level β m t / (m+1)) :
      log ((k : ℝ) + 1) ≤ 2 * log N := by
    have hk' : (k : ℝ) ≤ N := (Nat.cast_le.mpr (hk.trans (Nat.div_le_self _ _))).trans ha
    have h2 : 2 ≤ N := by linarith only [hl, Real.log_le_sub_one_of_pos hN]
    have hh' : (k : ℝ) + 1 ≤ N^2 := by nlinarith only [h2,hk']
    exact (Real.log_le_log (by positivity) hh').trans_eq (by rw [Real.log_pow]; norm_num)
  obtain ⟨hs⟩ := raw.squares.split hn hl hx hp ha₂ ha₁ (hh _ le_rfl)
  refine ⟨⟨raw.W, raw.Z, raw.nonneg, ?_, hs, raw.tensor⟩⟩
  intro k hk he
  obtain ⟨c⟩ := raw.matching k hk he
  exact c.split hn hl hx hp ha₂ ha₁ (hh k hk.le)

/-- Convert the cycle-count inputs for a whole block to the premises
of block_traces. The auxiliary tuple fits in n because the starting
level is at most half of n. -/
theorem data_of_counts {i : Fin 4} {x ρ β : ℝ} {size : ℕ → ℕ}
    (hμ : IsLaw μ) (hl : 10 ^ 15 ≤ log (n : ℝ))
    (hx : 0.0147 ≤ x) (hlog : x * log (n : ℝ) ≤ log (size (d i) : ℝ))
    (hb : 0 ≤ β) (hB : β ≤ B i)
    (hcut : BlockAux.cutoff ≤ size (d i)) (hsmall : 2 * size (d i) ≤ n)
    (hstep : ∀ m, d i ≤ m → m < M i → size (m+1) = WalkPower.nextSize β m (size m))
    (raw : ∀ m, d i ≤ m → m < M i → F n μ (size m) m ≤ 3 / 2 →
      Nonempty (RawCycleData n ρ x (power (gram μ) m 1) β m (size m)
        (F n μ (level β m (size m)) (m+1)))) :
    ∀ m, d i ≤ m → m < M i → F n μ (size m) m ≤ 3 / 2 →
      Nonempty (CycleData n (log n) ρ x (power (gram μ) m 1) β m (size m)
        (F n μ (level β m (size m)) (m+1))) := by
  have hs : 0 < size (d i) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, log_zero] at hlog
    exact (not_lt.mpr hlog) (mul_pos (by linarith only [hx]) (by linarith only [hl]))
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  intro m hlow hhigh htr
  have hmono := BlockRound.block_mono_ceil (t := size) hlow hb
    (fun j hj hj' => hstep j hj (hj'.trans hhigh))
  have hnu : nu i ≤ 2 := by fin_cases i <;> norm_num [nu]
  have ha : (level β m (size m) : ℝ) ≤ n := by
    refine le_trans (BlockAux.aux_bounds i (t := size) hb hB hcut hstep hlow hhigh).2.le ?_
    exact (mul_le_mul_of_nonneg_right hnu (Nat.cast_nonneg _)).trans (by exact_mod_cast hsmall)
  obtain ⟨c⟩ := raw m hlow hhigh htr
  exact c.bound hl hn hx ((power_law (gram_law hμ) m).1 _) (hs.trans_le hmono)
    (hlog.trans (Real.log_le_log (Nat.cast_pos.mpr hs) (Nat.cast_le.mpr hmono))) ha

end Six.WalkTraceLate
end
end

section
/- Six/BlockRatio.lean -/
/-!
The tuple ratio at paper.tex 2810–2832, with the cumulative rounding loss
made explicit. A fixed lower threshold on the initial tuple size absorbs
the ceilings in every full intervening block.
-/

namespace Six.BlockRatio

noncomputable section
open Real BlockNext BlockRound BlockCap

def threshold (i : Fin 4) : ℕ :=
  ⌈G (d i) (M i) (B i) * ((M i - d i : ℕ) : ℝ) /
      (S i ^ a i - G (d i) (M i) (B i))⌉₊

def minimumSize := max BlockAux.cutoff (Finset.univ.sup threshold)

theorem S_one_le (i : Fin 4) : 1 ≤ S i := by fin_cases i <;> norm_num [S]

theorem a_nonneg (i : Fin 4) : 0 ≤ a i := by fin_cases i <;> norm_num [a]

theorem a_mono {i j : Fin 4} (h : i ≤ j) : a i ≤ a j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | norm_num [a]

theorem S_le_scale (i j : Fin 4) : S i ≤ scale i j := by
  unfold scale
  split
  · exact le_rfl
  · linarith only [S_pos i]

/-- Cost of one whole block measured using the exponent of any later row. -/
theorem full {i j : Fin 4} (hij : i ≤ j) (q : Fin 4)
    {t : ℕ → ℕ} {β : ℝ} (hb : 0 ≤ β) (hbB : β ≤ B i)
    (ht : minimumSize ≤ t (d i))
    (hstep : ∀ u, d i ≤ u → u < M i →
      t (u+1) = ⌈(1 + β / ((u : ℝ)+1)) * (t u : ℝ)⌉₊) :
    (t (M i) : ℝ) ≤ scale i q ^ a j * (t (d i) : ℝ) := by
  have h0 : threshold i ≤ t (d i) :=
    (Finset.le_sup (f := threshold) (Finset.mem_univ i)).trans ((le_max_right _ _).trans ht)
  have hc := (div_le_iff₀ (sub_pos.mpr (G_lt i))).mp
    ((Nat.le_ceil _).trans (Nat.cast_le (α := ℝ) |>.mpr h0))
  apply (block_upper_G_ceil (d_lt_M i).le hb hbB hstep).trans
  calc
    _ ≤ S i ^ a i * (t (d i) : ℝ) := by linarith only [hc]
    _ ≤ _ := by
      have he := Real.rpow_le_rpow_of_exponent_le (S_one_le i) (a_mono hij)
      have hs := Real.rpow_le_rpow (S_pos i).le (S_le_scale i q) (a_nonneg j)
      exact mul_le_mul_of_nonneg_right (he.trans hs) (Nat.cast_nonneg _)

/-- A chain of complete blocks following the initial test, ending in row j. -/
inductive Tail (j : Fin 4) (s : ℝ) (n : ℕ) : ℝ → ℕ → Prop where
  | start : Tail j s n s n
  | more {i : Fin 4} (hi : i ≤ j) (q : Fin 4) {v : ℝ} {u : ℕ → ℕ}
      (past : Tail j s n v (u (d i))) {β : ℝ} (hb : 0 ≤ β) (hbB : β ≤ B i)
      (hstep : ∀ w, d i ≤ w → w < M i →
        u (w+1) = ⌈(1 + β / ((w : ℝ)+1)) * (u w : ℝ)⌉₊) :
      Tail j s n (scale i q * v) (u (M i))

theorem cumulative {j : Fin 4} {s v : ℝ} {n m : ℕ}
    (hs : 0 < s) (hn : minimumSize ≤ n) (h : Tail j s n v m) :
    n ≤ m ∧ 0 < v ∧ (m : ℝ) * (s / v) ^ a j ≤ (n : ℝ) := by
  induction h with
  | start => exact ⟨le_rfl, hs, by simp [div_self hs.ne']⟩
  | @more i hi q v u past β hb hbB hstep ih =>
    obtain ⟨hn', hv, hr⟩ := ih
    have hph := scale_pos i q
    refine ⟨hn'.trans (block_mono_ceil (d_lt_M i).le hb hstep), mul_pos hph hv, ?_⟩
    calc
      _ ≤ (scale i q ^ a j * (u (d i) : ℝ)) * (s / (scale i q * v)) ^ a j :=
        mul_le_mul_of_nonneg_right (full hi q hb hbB (hn.trans hn') hstep) (by positivity)
      _ = (u (d i) : ℝ) * (s / v) ^ a j := by
        rw [mul_comm (scale i q ^ a j), mul_assoc, ← Real.mul_rpow hph.le (by positivity)]
        congr 2
        field_simp
      _ ≤ _ := hr

theorem tuple_ratio {i j : Fin 4} {s v : ℝ} {N k : ℕ} {t : ℕ → ℕ}
    {β : ℝ} (hs : 0 < s) (hb : 0 ≤ β) (hbB : β ≤ B i)
    (ht : minimumSize ≤ t (d i)) (hN : 0 < N)
    (hstep : ∀ w, d i ≤ w → w < M i →
      t (w+1) = ⌈(1 + β / ((w : ℝ)+1)) * (t w : ℝ)⌉₊)
    (hdk : d i ≤ k) (hkM : k ≤ M i)
    (h : Tail j s (t (M i)) v N) :
    G (d i) k (B i) / G (d i) (M i) (B i) * (s / v) ^ a j -
      ((M i - k : ℕ) : ℝ) / (N : ℝ) ≤ (t k : ℝ) / (N : ℝ) := by
  have hn := ht.trans (block_mono_ceil (d_lt_M i).le hb hstep)
  have htail := (cumulative hs hn h).2.2
  have hn' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hg := zero_lt_one.trans_le (G_one_le (d i) (M i) (B_pos i).le)
  have hk := zero_lt_one.trans_le (G_one_le (d i) k (B_pos i).le)
  have hm := block_upper_G_ceil hkM hb hbB (t := t)
    (fun w hw hw' => hstep w (hdk.trans hw) hw')
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn', mul_assoc, mul_comm ((s / v) ^ a j)]
  apply (mul_le_mul_of_nonneg_left htail (div_pos hk hg).le).trans
  apply (mul_le_mul_of_nonneg_left hm (div_pos hk hg).le).trans
  rw [G_split hdk hkM]
  have hg' := zero_lt_one.trans_le (G_one_le k (M i) (B_pos i).le)
  exact le_of_eq (by field_simp)

end
end Six.BlockRatio
end

section
/- Six/BlockScore.lean -/
/-!
An analytic check of the grid inequality in paper.tex 2824–2832.
Write k = 2m and z = 333k/(d y²). After logarithms the required bound
reduces to a concave quadratic on a fixed interval.
-/

namespace Six.BlockScore

open Real BlockNext BlockCap BlockRatio
noncomputable section

private def quad (D b z : ℝ) :=
  ((D + b + 0.112) * z - b * 15.609375) * (35.45 - z) - z

private theorem endpoints {D b l h z : ℝ} (hlh : l < h) (hlz : l ≤ z) (hzh : z ≤ h)
    (hc : 0 ≤ D + b + 0.112) (hl : 0 ≤ quad D b l) (hh : 0 ≤ quad D b h) :
    0 ≤ quad D b z := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlh)
  rw [mul_zero]
  have hw := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hlz))
    (mul_nonneg (sub_nonneg.mpr hzh) (sub_nonneg.mpr hlh.le))
  calc
    _ ≤ (h-z) * quad D b l + (z-l) * quad D b h +
        (D + b + 0.112) * (z-l) * ((h-z) * (h-l)) :=
      add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hzh) hl)
        (mul_nonneg (sub_nonneg.mpr hlz) hh)) hw
    _ = _ := by unfold quad; ring

def logUpper : Fin 4 → ℝ := ![6.93148, 2.77259, 2.07945, 1.79176]
def lossUpper : Fin 4 → ℝ := ![6.93148, 2.77259, 2.07945, 1.38630]

def charge (i j : Fin 4) (k : ℕ) : ℝ :=
  if k = 4 then 0.0054 else max 0 (B i - a j / 2) * lossUpper i

def base (i j : Fin 4) (k : ℕ) : ℝ :=
  a j / 2 * (-0.86305 + 2 * scaleLower i - logUpper i) - charge i j k

private theorem table {i j : Fin 4} (hij : i ≤ j) {k : ℕ} (hdk : d i ≤ k)
    (hk : k = 4 ∨ 6 ≤ k) :
    0 ≤ base i j k + a j / 2 + 0.112 ∧
    0 ≤ quad (base i j k) (a j / 2) (if k = 4 then 13.32 else 14.27) ∧
    0 ≤ quad (base i j k) (a j / 2) 20.8125 := by
  rcases hk with rfl | hk
  · have hi : i = 3 := by
      fin_cases i <;> first | rfl | norm_num [d] at hdk
    subst i
    have hj : j = 3 := by omega
    subst j
    norm_num [quad, base, charge, scaleLower, logUpper, a]
  have h4 : k ≠ 4 := by omega
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | norm_num [quad, base, charge, scaleLower, logUpper, lossUpper, a, B, h4, max_def]

theorem score {i j : Fin 4} (hij : i ≤ j) {k : ℕ} (hdk : d i ≤ k)
    (hk : k = 4 ∨ 6 ≤ k) {z : ℝ}
    (hl : 16.65 * (k : ℝ) / ((k : ℝ) + 1) ≤ z) (hu : z ≤ 20.8125) :
    -0.112 ≤ base i j k + a j / 2 * (1 - 15.609375 / z) - 1 / (35.45 - z) := by
  have hlo : (if k = 4 then 13.32 else 14.27) ≤ z := by
    apply le_trans _ hl
    rw [le_div_iff₀ (by positivity)]
    rcases hk with rfl | hk'
    · norm_num
    have h4 : k ≠ 4 := by omega
    simp only [h4, ↓reduceIte]
    linarith only [show (6 : ℝ) ≤ k by exact_mod_cast hk']
  obtain ⟨c, l, h⟩ := table hij hdk hk
  have hs := endpoints (by split <;> norm_num) hlo hu c l h
  have hz : 0 < z := lt_of_lt_of_le (by split <;> norm_num) hlo
  have h35 : 0 < 35.45 - z := by linarith only [hu]
  unfold quad at hs
  field_simp
  linarith only [hs]

theorem log_prob {p : ℝ} (hp : 15 ≤ p) :
    -(1 / (p - 0.55)) ≤ log (1 - 1/p) := by
  have h1 : 0 < p := by linarith
  have h2 : 0 < p-1 := by linarith
  have h3 : 0 < p-0.55 := by linarith
  have hi := (le_div_iff₀ h2).2 (show 1 * (p-1) ≤ p by linarith)
  have hh := (Real.self_le_sinh_iff.2 (Real.log_nonneg hi)).trans
    (Real.sinh_log (div_pos h1 h2)).le
  rw [inv_div, Real.log_div h1.ne' h2.ne'] at hh
  rw [show 1 - 1/p = (p-1)/p by field_simp, Real.log_div h2.ne' h1.ne']
  have hx : (p/(p-1) - (p-1)/p)/2 ≤ 1 / (p-0.55) := by
    field_simp
    linarith only [hp]
  linarith only [hx, hh]

theorem log_goal : log (0.447 / 0.49999) < -0.112 := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (0.447 / 0.49999 : ℝ) / (2^3 / 3^2) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (x := 2^3)
    (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num at h ⊢
  linarith only [h, Real.log_two_lt_d9, Real.log_three_gt_d9]

end
end Six.BlockScore
end

section
/- Six/BlockGridG.lean -/
/-!
# Product ratios in the entropy price

Paper.tex, lines 2811–2833. The midpoint estimate gives the cost of
the uncompleted powers. On reaching all powers only the radius bound
is needed.
-/

namespace Six.BlockGridG

open Real Six.BlockRound

theorem log_G_mid {d k M : ℕ} {B : ℝ} (hdk : d ≤ k) (hkM : k ≤ M) (hB : 0 ≤ B) :
    B * Real.log (((k : ℝ) + 1/2) / ((M : ℝ) + 1/2)) ≤
      Real.log (G d k B / G d M B) := by
  have hdk' := zero_lt_one.trans_le (G_one_le d k hB)
  have hkM' := zero_lt_one.trans_le (G_one_le k M hB)
  have h := (Real.log_le_iff_le_exp hkM').mpr (G_le_exp k M hB)
  have h' := h.trans (mul_le_mul_of_nonneg_left (BlockCap.midpoint hkM) hB)
  rw [Real.log_div (by positivity) (by positivity)] at h'
  rw [Real.log_div (by positivity) (by positivity), G_split hdk hkM,
    Real.log_div hdk'.ne' (mul_pos hdk' hkM').ne', Real.log_mul hdk'.ne' hkM'.ne']
  linarith only [h']

theorem log_G {d k M : ℕ} {B : ℝ} (hdk : d ≤ k) (hkM : k ≤ M) (hB : 0 ≤ B)
    (hk : 0 < k) :
    B * Real.log ((k : ℝ) / (M : ℝ)) ≤ Real.log (G d k B / G d M B) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr (hk.trans_le hkM)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hB)
    (log_G_mid hdk hkM hB)
  rw [div_le_div_iff₀ hM' (by positivity)]
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hkM]

private theorem terminal :
    (0.447 : ℝ) * (1.015*4/3.05) ^ (0.126 : ℝ) < 0.49999*(1-1/15) := by
  rw [mul_comm, ← lt_div_iff₀ (by norm_num), Real.rpow_def_of_pos (by norm_num),
    ← Real.lt_log_iff_exp_lt (by norm_num)]
  have hl := Real.le_log_one_add_of_nonneg
    (show (0 : ℝ) ≤ 0.49999*(1-1/15)/0.447 - 1 by norm_num)
  rw [show (1 : ℝ) + (0.49999*(1-1/15)/0.447 - 1) = 0.49999*(1-1/15)/0.447 by ring] at hl
  have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.015*4/3.05 by norm_num)
  linarith only [hl, hu]

theorem saturated {p a S y : ℝ} (hp : 15 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 0.126)
    (hS : 0 < S) (hy : 0 < y) (hy' : y ≤ 4*S) :
    0.447 * (1.015*y/3.05)^a < 0.49999*(1-1/p)*S^a := by
  have hratio : 1.015*y/3.05 ≤ 1.015*4/3.05*S := by
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy' (by norm_num)) (by norm_num)
  have hp' : 1/p ≤ 1/15 := one_div_le_one_div_of_le (by norm_num) hp
  have hc : 0.49999*(1-1/15) ≤ 0.49999*(1-1/p) := by linarith only [hp']
  have hSa := Real.rpow_pos_of_pos hS a
  have hb := Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ 1.015*4/3.05 by norm_num) ha'
  calc
    0.447 * (1.015*y/3.05)^a ≤ 0.447 * (1.015*4/3.05*S)^a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio ha) (by norm_num)
    _ = 0.447 * (1.015*4/3.05)^a * S^a := by
      rw [Real.mul_rpow (by norm_num) hS.le, mul_assoc]
    _ < _ := mul_lt_mul_of_pos_right
      ((lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num)) terminal).trans_le hc) hSa

end Six.BlockGridG
end

section
/- Six/BlockGrid.lean -/
/-!
# Choosing the entropy test in a power block

Paper.tex, lines 2807–2833. The last admissible earlier block is within
200 steps. At most 280 powers of the mesh ratio are needed, including
transitions at which the radius is doubled.
-/

namespace Six.BlockGrid
open Real Six.BlockNext

noncomputable section

def mesh (h : ℕ) : ℝ := 4 * 1.015 ^ h

def trials (i : Fin 4) (y : ℝ) : ℕ :=
  min (M i / 2) (max (d i / 2) ⌊(d i : ℝ) * y^2 / 40 + 1/2⌋₊)

def P (i : Fin 4) (y : ℝ) : ℝ :=
  36 - 666 * (trials i y : ℝ) / ((d i : ℝ) * y^2)

theorem d_ge (i : Fin 4) : 4 ≤ d i := by fin_cases i <;> decide

theorem trials_range (i : Fin 4) (y : ℝ) :
    d i ≤ 2 * trials i y ∧ 2 * trials i y ≤ M i := by
  have he : d i = 2 * (d i / 2) := by fin_cases i <;> decide
  have hdM : d i / 2 ≤ M i / 2 := Nat.div_le_div_right (d_lt_M i).le
  constructor
  · calc
      d i = 2 * (d i / 2) := he
      _ ≤ _ := Nat.mul_le_mul_left 2 (le_min hdM (le_max_left _ _))
  · exact (Nat.mul_le_mul_left 2 (min_le_left _ _)).trans (Nat.mul_div_le _ _)

/-- The floor can add at most a half. For three or more trials this is
absorbed by the gap between 40 and 32. -/
theorem trials_le (i : Fin 4) {y : ℝ} (hy : 4 ≤ y) :
    32 * (trials i y : ℝ) ≤ (d i : ℝ) * y^2 := by
  have hd : (4 : ℝ) ≤ d i := by exact_mod_cast d_ge i
  have hy' : 16 ≤ y^2 := by nlinarith
  have hdy : 64 ≤ (d i : ℝ) * y^2 := by nlinarith
  by_cases hm : trials i y ≤ 2
  · have hm' : (trials i y : ℝ) ≤ 2 := by exact_mod_cast hm
    linarith only [hdy, hm']
  have hm' : (3 : ℝ) ≤ trials i y := by exact_mod_cast (show 3 ≤ trials i y by omega)
  have h := min_le_right (M i / 2)
    (max (d i / 2) ⌊(d i : ℝ) * y^2 / 40 + 1/2⌋₊)
  change trials i y ≤ _ at h
  rcases le_max_iff.mp h with h | h
  · have hd' : 2 * (trials i y : ℝ) ≤ d i := by exact_mod_cast (show 2 * trials i y ≤ d i by omega)
    linarith only [hd', mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg (α := ℝ) (d i))]
  · have hf := (Nat.cast_le (α := ℝ) |>.mpr h).trans (Nat.floor_le (by positivity))
    linarith only [hf, hm']

theorem P_lower (i : Fin 4) {y : ℝ} (hy : 4 ≤ y) : 15.1875 ≤ P i y := by
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hy' : 0 < y := by linarith
  unfold P
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith only [trials_le i hy]

theorem z_bounds (i : Fin 4) {y : ℝ} (hy : 4 ≤ y) {k : ℕ}
    (hk : k = 2 * trials i y) (hkM : k < M i) :
    16.65*(k:ℝ)/((k:ℝ)+1) ≤ 333*(k:ℝ)/((d i : ℝ)*y^2) ∧
      333*(k:ℝ)/((d i : ℝ)*y^2) ≤ 20.8125 := by
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hy' : 0 < y := by linarith
  have hk' : (k : ℝ) = 2 * (trials i y : ℝ) := by exact_mod_cast hk
  constructor
  · have he : M i = 2 * (M i / 2) := by fin_cases i <;> decide
    have ht : trials i y < M i / 2 := by omega
    have hf : ⌊(d i : ℝ) * y^2 / 40 + 1/2⌋₊ ≤ trials i y := by
      unfold trials at ht ⊢
      omega
    have h := Nat.lt_floor_add_one ((d i : ℝ) * y^2 / 40 + 1/2)
    have hf' := Nat.cast_le (α := ℝ) |>.mpr hf
    have hdy : (d i : ℝ)*y^2 ≤ 20 * ((k:ℝ)+1) := by linarith only [h, hf', hk']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hdy (Nat.cast_nonneg (α := ℝ) k)]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [trials_le i hy, hk']

theorem mesh_ge (h : ℕ) : 4 ≤ mesh h :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

theorem mesh_exists {v : ℝ} (hv : 4 ≤ v) (hv' : v < 4 * 64.44) :
    ∃ h : ℕ, h < 280 ∧ mesh h ≤ v ∧ v < 1.015 * mesh h := by
  obtain ⟨h, hh, hh'⟩ := exists_nat_pow_near
    (show 1 ≤ v/4 by linarith) (show (1 : ℝ) < 1.015 by norm_num)
  have he : h < 280 := by
    by_contra! hge
    have hpow : (64.44 : ℝ) ≤ 1.015 ^ 280 := by
      rw [show 280 = 20 * 14 from rfl, pow_mul]
      have hu : (1.3468 : ℝ) ≤ 1.015^20 := by norm_num
      exact le_trans (by norm_num : (64.44 : ℝ) ≤ 1.3468^14)
        (pow_le_pow_left₀ (by norm_num) hu 14)
    have hbad := hpow.trans ((pow_le_pow_right₀ (by norm_num) hge).trans hh)
    linarith only [hbad, hv']
  rw [pow_succ] at hh'
  refine ⟨h, he, ?_, ?_⟩ <;> unfold mesh <;> linarith only [hh, hh']

def radius (s : ℝ) (i : Fin 4) : ℝ :=
  s / (112 * D i * Real.sqrt (d i))

private theorem radius_bounds (i : Fin 4) {s : ℝ} (hs : 0 < s) :
    s / 20160 ≤ radius s i ∧ radius s i < 4*s := by
  have hd : (4 : ℝ) ≤ d i := by exact_mod_cast d_ge i
  have hd' : (d i : ℝ) ≤ 128 := by exact_mod_cast d_le i
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (d i))
  have hlo : 2 ≤ Real.sqrt (d i) := by nlinarith [Real.sqrt_nonneg (d i)]
  have hhi : Real.sqrt (d i) ≤ 12 := by nlinarith
  have hD : 1 ≤ D i ∧ D i ≤ 15 := by fin_cases i <;> norm_num [D]
  have hp : 1 ≤ 112 * D i * Real.sqrt (d i) := by nlinarith [hD.1]
  have hup : 112 * D i * Real.sqrt (d i) ≤ 20160 := by nlinarith [hD.2]
  refine ⟨div_le_div_of_nonneg_left hs.le (zero_lt_one.trans_le hp) hup, ?_⟩
  unfold radius
  exact lt_of_le_of_lt (div_le_self hs.le hp) (by linarith)

theorem scale_bounds (i k : Fin 4) : 2 ≤ scale i k ∧ scale i k ≤ 64.44 := by
  fin_cases i <;> fin_cases k <;> norm_num [scale, S]

private theorem factor_200 : (4 : ℝ) * 20160 * Real.exp 100 ≤ 2 ^ 200 := by
  have he : Real.exp 100 ≤ 3^100 := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  linarith only [he]

section
variable {s : ℕ → ℝ} {row : ℕ → Fin 4} {j : ℕ} {r : ℝ}

theorem scale_growth (hs : ∀ k, k ≤ j → 0 < s k)
    (hstep : ∀ k, k < j → s (k+1) = scale (row k) (row (k+1)) * s k)
    {b : ℕ} (hb : b ≤ j) :
    (2 : ℝ) ^ (j-b) * s b ≤ s j := by
  induction j, hb using Nat.le_induction with
  | base => simp
  | succ k hbk ih =>
    have hk := ih (fun i hi => hs i (Nat.le_succ_of_le hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    rw [Nat.succ_sub hbk, pow_succ', mul_assoc, hstep k (Nat.lt_succ_self k)]
    exact (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (scale_bounds _ _).1 (hs k (Nat.le_succ k)).le)

/-- A ball in the integration window selects a latest admissible block. -/
theorem latest (hj : 200 ≤ j) (hs : ∀ k, k ≤ j → 0 < s k)
    (hstep : ∀ k, k < j → s (k+1) = scale (row k) (row (k+1)) * s k)
    (hr : Real.exp (-100) * radius (s j) (row j) ≤ r)
    (hr' : r ≤ radius (s j) (row j)) :
    ∃ b, j - 200 ≤ b ∧ b < j ∧ (∀ k, b < k → k ≤ j → r < 4 * s k) ∧
      4 ≤ r / s b ∧ r / s b < 4 * scale (row b) (row (b+1)) := by
  classical
  have hs' := hs j le_rfl
  have low : 4 * s (j-200) ≤ r := by
    have grow := scale_growth hs hstep (Nat.sub_le j 200)
    rw [show j - (j - 200) = 200 by omega] at grow
    apply le_trans _ hr
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    apply le_trans _ (radius_bounds (row j) hs').1
    rw [le_div_iff₀ (by norm_num)]
    have hf := mul_le_mul_of_nonneg_right factor_200 (hs _ (Nat.sub_le j 200)).le
    linarith only [hf, grow]
  let F := (Finset.range (j+1)).filter (fun k => 4 * s k ≤ r)
  have hmem : ∀ k, k ∈ F ↔ k ≤ j ∧ 4 * s k ≤ r := by simp [F]
  have h0 := (hmem (j-200)).mpr ⟨Nat.sub_le _ _, low⟩
  have hn : F.Nonempty := ⟨_, h0⟩
  let b := F.max' hn
  have hb := (hmem b).mp (F.max'_mem hn)
  have hbj : b < j := by
    have hne : b ≠ j := by
      intro he
      have h1 := hb.2
      rw [he] at h1
      exact (not_lt_of_ge (h1.trans hr')) (radius_bounds (row j) hs').2
    exact lt_of_le_of_ne hb.1 hne
  have hlast : ∀ k, b < k → k ≤ j → r < 4 * s k := by
    intro k hbk hkj
    by_contra! hk
    exact (not_le_of_gt hbk) (Finset.le_max' F k ((hmem k).mpr ⟨hkj, hk⟩))
  refine ⟨b, Finset.le_max' _ _ h0, hbj, hlast, (le_div_iff₀ (hs b hb.1)).mpr hb.2, ?_⟩
  rw [div_lt_iff₀ (hs b hb.1), mul_assoc, ← hstep b hbj]
  exact hlast _ (Nat.lt_succ_self b) hbj

theorem entropy_grid (hj : 200 ≤ j) (hs : ∀ k, k ≤ j → 0 < s k)
    (hstep : ∀ k, k < j → s (k+1) = scale (row k) (row (k+1)) * s k)
    (hr : Real.exp (-100) * radius (s j) (row j) ≤ r)
    (hr' : r ≤ radius (s j) (row j)) :
    ∃ b h : ℕ, j - 200 ≤ b ∧ b < j ∧ h < 280 ∧
      mesh h ≤ r / s b ∧ r / s b < 1.015 * mesh h ∧
      mesh h < 4 * scale (row b) (row (b+1)) ∧
      d (row b) ≤ 2 * trials (row b) (mesh h) ∧ 2 * trials (row b) (mesh h) ≤ M (row b) ∧
      15 < P (row b) (mesh h) := by
  obtain ⟨b, hbj, hb, _, hlow, hhigh⟩ := latest hj hs hstep hr hr'
  obtain ⟨h, hh, hy, hy'⟩ := mesh_exists hlow
    (hhigh.trans_le (mul_le_mul_of_nonneg_left (scale_bounds _ _).2 (by norm_num)))
  exact ⟨b, h, hbj, hb, hh, hy, hy', hy.trans_lt hhigh, (trials_range _ _).1,
    (trials_range _ _).2, lt_of_lt_of_le (by norm_num) (P_lower _ (mesh_ge h))⟩

end
end
end Six.BlockGrid
end

section
/- Six/BlockPrice.lean -/
/-!
# The entropy grid constant

Paper.tex 2810–2832. The numerical inequality holds throughout the indicated
range of real y. In particular it covers all mesh points and both choices
of multiplier, including a step which crosses a block boundary.
-/

namespace Six.BlockPrice

open Real BlockNext BlockRound BlockCap BlockGrid BlockGridG BlockRatio BlockScore

noncomputable section

private theorem M_log (i : Fin 4) :
    log ((M i : ℝ) / d i) ≤ logUpper i := by
  fin_cases i <;> norm_num [M, d, logUpper]
  · rw [show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9]

private theorem small_loss {i : Fin 4} {k : ℕ} (hdk : d i ≤ k) (hk : 6 ≤ k) :
    log ((M i : ℝ) / k) ≤ lossUpper i := by
  by_cases hi : i = 3
  · subst i
    change log ((24 : ℝ) / k) ≤ 1.38630
    have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : (24 : ℝ) / k ≤ 2^2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    apply (Real.log_le_log (by positivity) h4).trans
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hm : 0 < (M i : ℝ) := Nat.cast_pos.mpr ((d_pos i).trans (d_lt_M i))
  rw [show lossUpper i = logUpper i by
    fin_cases i <;> first | rfl | exact absurd rfl hi]
  apply le_trans _ (M_log i)
  exact Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_left hm.le hd (Nat.cast_le.mpr hdk))

private theorem tiny_loss :
    -(0.0054 : ℝ) ≤ 0.0696 * log ((4 + 1/2) / (24 + 1/2)) + 0.126 / 2 * log (24/4) := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < ((24 + 1/2) / (4 + 1/2) : ℝ) / (3^3 / 5) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (x := 3^3) (by norm_num) (by norm_num), Real.log_pow,
      ← inv_div (4 + 1/2) (24 + 1/2), Real.log_inv] at h
  rw [show (24 : ℝ) / 4 = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  norm_num at h ⊢
  linarith only [h, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_two_gt_d9,
    Real.log_three_gt_d9]

private theorem compensate {i j : Fin 4} (hij : i ≤ j) {k : ℕ}
    (hdk : d i ≤ k) (hkM : k ≤ M i) (hk : k = 4 ∨ 6 ≤ k) :
    -charge i j k ≤ log (G (d i) k (B i) / G (d i) (M i) (B i)) +
      a j / 2 * log ((M i : ℝ) / k) := by
  rcases hk with rfl | hk
  · have hi : i = 3 := by
      fin_cases i <;> first | rfl | norm_num [d] at hdk
    subst i
    have hj : j = 3 := by omega
    subst j
    have h := log_G_mid hdk hkM (B_pos 3).le
    norm_num [B, a, M, charge] at h ⊢
    have t := tiny_loss
    norm_num at t
    linarith only [t, h]
  · have hk' : 0 < k := by omega
    have hk'' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk'
    have hp := Real.log_nonneg (show (1 : ℝ) ≤ M i / (k : ℝ) from
      (one_le_div hk'').2 (Nat.cast_le.mpr hkM))
    have h := log_G hdk hkM (B_pos i).le hk'
    rw [← inv_div (M i : ℝ) (k : ℝ), Real.log_inv] at h
    have hr := mul_le_mul (le_max_right (0 : ℝ) (B i - a j / 2))
      (small_loss hdk hk) hp (le_max_left _ _)
    simp only [charge, show k ≠ 4 by omega, ↓reduceIte]
    linarith only [h, hr]

private theorem z_log {u v z y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hy : 0 < y) (hz : z = 333 * u / (v * y ^ 2)) :
    -0.86305 + (1 - 15.609375 / z) + log v - log u ≤
      -2 * log (1.015 * y / 3.05) := by
  have hp : 0 < z := by rw [hz]; positivity
  have ht := Real.log_le_sub_one_of_pos (show 0 < 15.609375 / z by positivity)
  have hx := Real.log_le_log (show 0 < 1.015 * y / 3.05 by positivity)
    (show 1.015 * y / 3.05 ≤ y / 3 by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hy])
  rw [Real.log_div hy.ne' (by norm_num)] at hx
  have he : (15.609375 : ℝ) / z = 3 * v * y^2 / (2^6 * u) := by
    rw [hz]
    field_simp
    ring
  rw [he, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hv.ne',
    Real.log_mul (by positivity) hu.ne', Real.log_pow, Real.log_pow, ← he] at ht
  norm_num at ht
  linarith only [ht, hx, Real.log_three_gt_d9, Real.log_two_lt_d9]

private theorem log_price {i j : Fin 4} (hij : i ≤ j) {k : ℕ} {z y S' : ℝ}
    (hdk : d i ≤ k) (hkM : k ≤ M i) (hk : k = 4 ∨ 6 ≤ k)
    (hy : 0 < y) (hS : S i ≤ S') (hz : z = 333 * k / ((d i : ℝ) * y ^ 2)) :
    base i j k + a j / 2 * (1 - 15.609375 / z) ≤
      log (G (d i) k (B i) / G (d i) (M i) (B i)) +
      a j * log S' - a j * log (1.015 * y / 3.05) := by
  have hd : 0 < (d i : ℝ) := Nat.cast_pos.mpr (d_pos i)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr ((d_pos i).trans_le hdk)
  have hm : 0 < (M i : ℝ) := Nat.cast_pos.mpr ((d_pos i).trans (d_lt_M i))
  have ht := compensate hij hdk hkM hk
  have hu := M_log i
  rw [Real.log_div hm.ne' hk'.ne'] at ht
  rw [Real.log_div hm.ne' hd.ne'] at hu
  have hlog := (log_S_lower i).trans (Real.log_le_log (S_pos i) hS)
  have hq : -0.86305 + 2 * scaleLower i - logUpper i +
      (1 - 15.609375 / z) + (log (M i) - log k) ≤
      2 * log S' - 2 * log (1.015 * y / 3.05) := by
    linarith only [z_log hk' hd hy hz, hu, hlog]
  unfold base
  linarith only [ht, mul_le_mul_of_nonneg_left hq (a_nonneg j)]

private theorem product {p y S' u b : ℝ} (hp : 15 ≤ p)
    (hy : 0 < y) (hS : 0 < S') (hu : 0 < u)
    (h : -0.112 ≤ log u + b * log S' - b * log y - 1 / (p - 0.55)) :
    0.447 * y ^ b < 0.49999 * (1 - 1/p) * u * S' ^ b := by
  have hp' : 0 < p := by linarith
  have hq : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_iff₀ hp').2 (by linarith))
  have ht := log_goal
  rw [Real.log_div (by norm_num) (by norm_num)] at ht
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hu.ne',
    Real.log_mul (by norm_num) hq.ne', Real.log_rpow hy, Real.log_rpow hS]
  linarith only [h, ht, log_prob hp]

theorem grid {i j : Fin 4} (hij : i ≤ j) {y S' : ℝ}
    (hy : 4 ≤ y) (hS : S i ≤ S') (hys : y ≤ 4*S') :
    0.447 * (1.015 * y / 3.05) ^ a j <
      0.49999 * (1 - 1 / P i y) *
      (G (d i) (2 * trials i y) (B i) / G (d i) (M i) (B i)) * S' ^ a j := by
  have hy' : 0 < y := by linarith only [hy]
  have hp : 15 ≤ P i y := by linarith only [P_lower i hy]
  have hS' := (S_pos i).trans_le hS
  have hG := zero_lt_one.trans_le (G_one_le (d i) (M i) (B_pos i).le)
  obtain ⟨hdk, hkM⟩ := trials_range i y
  rcases lt_or_eq_of_le hkM with h | h
  · have hg := zero_lt_one.trans_le (G_one_le (d i) (2 * trials i y) (B_pos i).le)
    apply product hp (by positivity) hS' (div_pos hg hG)
    let z := 333 * ((2 * trials i y : ℕ) : ℝ) / ((d i : ℝ) * y ^ 2)
    obtain ⟨hl, hu⟩ := z_bounds i hy rfl h
    have h4 : 2 * trials i y = 4 ∨ 6 ≤ 2 * trials i y := by
      have := d_ge i
      omega
    have hz : P i y - 0.55 = 35.45 - z := by
      unfold z P
      push_cast
      ring
    rw [hz]
    exact (score hij hdk h4 hl hu).trans (sub_le_sub
      (log_price hij hdk h.le h4 hy' hS rfl) le_rfl)
  · rw [h, div_self hG.ne', mul_one]
    exact saturated hp (a_nonneg j) (by fin_cases j <;> norm_num [a]) hS' hy' hys

end
end Six.BlockPrice
end
