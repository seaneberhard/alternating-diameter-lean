import Six.WalkPower
import Six.BlockAux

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
