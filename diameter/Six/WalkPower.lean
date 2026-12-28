import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive powers of a positive walk

Paper, lines 1619–1637 and 1681–1689. We index the nonconstant harmonic
eigenvalues with repetition. This keeps the common spectrum of all powers
explicit. The low-level argument generalises the fixed power comparison in
`Sharper/SharpThin.lean`. At high levels we compare to the auxiliary tuple size.
-/

noncomputable section
namespace Six.WalkPower

open Real Finset

variable {k t v a m : ℕ} {x β L : ℝ}

/-- Compare two binomial coefficients by comparing the individual factors
in their falling factorials. -/
lemma chooseScale {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hv : k ≤ v) (ht : k ≤ t)
    (h : ∀ j : ℕ, j < k → u * ((v : ℝ) - j) ≤ w * ((t : ℝ) - j)) :
    u ^ k * (v.choose k : ℝ) ≤ w ^ k * (t.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega) (by omega) (fun j hj => h j (by omega))
    have eq (n : ℕ) (hn : k ≤ n) : (n.choose (k+1) : ℝ) * (k + 1 : ℝ) =
        n.choose k * ((n : ℝ) - k) := by
      have e := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n k)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn] using e
    have hv' : (k : ℝ) ≤ v := Nat.cast_le.mpr (by omega)
    have z := mul_le_mul prev (h k (by omega)) (mul_nonneg hu (sub_nonneg.mpr hv'))
      (by positivity)
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < k + 1 by positivity)
    rw [mul_assoc, mul_assoc (w ^ _), eq v (by omega), eq t (by omega), pow_succ, pow_succ]
    linarith only [z]

lemma copiesLower (hk : 4 * k ≤ t) : (4 : ℝ) ^ k ≤ t.choose k := by
  have h : 4 * (k : ℝ) ≤ t := by exact_mod_cast hk
  have b := chooseScale (k := k) (v := k) (t := t) (u := 4) (w := 1)
    (by norm_num) (by norm_num) le_rfl (by omega)
    (fun j _ => by linarith only [h, Nat.cast_nonneg (α := ℝ) j])
  simpa using b

/-- The new multiplicity on a low level has growth at most exp(.094 k / m). -/
lemma copiesUpper (hm : 0 < m) (hk : 4 * k ≤ t) (htv : t ≤ v)
    (hstep : (m : ℝ) * (v - (t : ℝ)) ≤ 141 / 2000 * t) :
    (v.choose k : ℝ) ≤ exp (47 / (500 * (m : ℝ))) ^ k * t.choose k := by
  have mp : 0 < (m : ℝ) := by positivity
  have h : 4 * (k : ℝ) ≤ t := by exact_mod_cast hk
  rw [← one_mul (v.choose k : ℝ), ← one_pow k]
  apply chooseScale (by norm_num) (by positivity) (by omega) (by omega)
  intro j hj
  have hj' : (j : ℝ) < k := by exact_mod_cast hj
  have p : 0 ≤ (t : ℝ) - j := by linarith only [h, hj', Nat.cast_nonneg (α := ℝ) j]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _) p)
  field_simp
  linarith only [hstep, h, hj']

/-- One extra power pays for all new copies, with a gain of exp(-k/m)
on each nonconstant level up to t/4. -/
lemma lowLevel (hm : 0 < m) (hk : 4 * k ≤ t) (htv : t ≤ v)
    (hstep : (m : ℝ) * (v - (t : ℝ)) ≤ 141 / 2000 * t)
    (hx : 0 ≤ x) (hcost : (t.choose k : ℝ) * x ^ m ≤ 1) :
    (v.choose k : ℝ) * x ^ (m+1) ≤
      exp (-(k : ℝ) / m) * ((t.choose k : ℝ) * x ^ m) := by
  let u := exp (47 / (500 * (m : ℝ)))
  let w := exp (-1 / (m : ℝ))
  have mp : 0 < (m : ℝ) := by positivity
  have price : u ^ m ≤ w ^ m * 4 := by
    unfold u w
    rw [← exp_nat_mul, ← exp_nat_mul, show (m : ℝ) * (47 / (500 * (m : ℝ))) =
      47 / 500 by field_simp, show (m : ℝ) * (-1 / (m : ℝ)) = -1 by field_simp]
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity)
      (by norm_num), log_exp, log_exp, log_four_eq]
    linarith only [Real.log_two_gt_d9]
  have hu : 0 < u := exp_pos _
  have hw : 0 < w := exp_pos _
  have lim : (u ^ k * x) ^ m ≤ (w ^ k) ^ m := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k m, pow_mul, pow_mul]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) price k)
      (show 0 ≤ x ^ m by positivity)).trans
    rw [mul_pow, mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      ((mul_le_mul_of_nonneg_right (copiesLower hk) (by positivity)).trans hcost)
  have gain : u ^ k * x ≤ w ^ k :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) hm.ne').mp lim
  have grow : (v.choose k : ℝ) ≤ u ^ k * t.choose k := copiesUpper hm hk htv hstep
  have ew : exp (-(k : ℝ) / m) = w ^ k := by
    unfold w
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [pow_succ, ew]
  apply (mul_le_mul_of_nonneg_right grow (show 0 ≤ x ^ m * x by positivity)).trans
  calc
    _ = u ^ k * x * ((t.choose k : ℝ) * x ^ m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right gain (by positivity)

/-- The ratio at a high level decays exponentially in the unused tuple places. -/
lemma highLevel (ha : 0 < a) (hva : v ≤ a) (hk : t ≤ 4 * k) :
    (v.choose k : ℝ) ≤ exp (-(((a : ℝ) - v) * t / (4 * a))) * a.choose k := by
  by_cases kv : k ≤ v
  · have ap : 0 < (a : ℝ) := by positivity
    have va : (v : ℝ) ≤ a := by exact_mod_cast hva
    have ck : (v.choose k : ℝ) ≤ ((v : ℝ) / a) ^ k * a.choose k := by
      rw [← one_mul (v.choose k : ℝ), ← one_pow k]
      apply chooseScale (by norm_num) (by positivity) kv (by omega)
      intro j _
      have hj := mul_le_mul_of_nonneg_right va (Nat.cast_nonneg (α := ℝ) j)
      field_simp
      linarith only [hj]
    apply ck.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have e : (v : ℝ) / a ≤ exp (-(((a : ℝ) - v) / a)) := by
      apply le_trans _ (add_one_le_exp _)
      field_simp
      linarith
    apply (pow_le_pow_left₀ (by positivity) e k).trans
    rw [← exp_nat_mul, Real.exp_le_exp]
    have hk' : (t : ℝ) ≤ 4 * k := by exact_mod_cast hk
    have h := mul_le_mul_of_nonneg_left hk' (sub_nonneg.mpr va)
    field_simp
    linarith only [h]
  · rw [Nat.choose_eq_zero_of_lt (by omega : v < k), Nat.cast_zero]
    positivity

variable {ι : Type*} [Fintype ι] {lev : ι → ℕ} {eig : ι → ℝ}

/-- The constant vector contributes 1. All other eigenvalues occur once per
copy at their harmonic level. -/
def trace (lev : ι → ℕ) (eig : ι → ℝ) (t m : ℕ) : ℝ :=
  1 + ∑ i, (t.choose (lev i) : ℝ) * (eig i) ^ m

/-- Paper, lines 1685–1689. Split the finite sum at t/4. -/
theorem shorten {M : ℕ} (hlev : ∀ i, 1 ≤ lev i) (heig : ∀ i, 0 ≤ eig i)
    (hm : 0 < m) (hM : m ≤ M) (htv : t ≤ v) (hva : v ≤ a) (ha : 0 < a)
    (hstep : (m : ℝ) * (v - (t : ℝ)) ≤ 141 / 2000 * t)
    (hold : trace lev eig t m ≤ 3 / 2) :
    trace lev eig v (m+1) ≤ 1 + exp (-(1 / M)) / 2 +
      exp (-(((a : ℝ) - v) * t / (4 * a))) * trace lev eig a (m+1) := by
  have Mp : 0 < M := hm.trans_le hM
  unfold trace at hold ⊢
  have nonneg (r s : ℕ) (i : ι) : 0 ≤ (r.choose (lev i) : ℝ) * eig i ^ s :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (heig i) s)
  have each (i : ι) (hi : i ∈ (univ : Finset ι)) :
      (v.choose (lev i) : ℝ) * eig i ^ (m+1) ≤
        exp (-(1 / M)) * ((t.choose (lev i) : ℝ) * eig i ^ m) +
        exp (-(((a : ℝ) - v) * t / (4 * a))) *
          ((a.choose (lev i) : ℝ) * eig i ^ (m+1)) := by
    rcases le_total (4 * lev i) t with low | high
    · have cost : (t.choose (lev i) : ℝ) * eig i ^ m ≤ 1 :=
        (single_le_sum (f := fun j => (t.choose (lev j) : ℝ) * eig j ^ m)
          (fun j _ => nonneg _ _ j) hi).trans (by linarith only [hold])
      have e : exp (-(lev i : ℝ) / m) ≤ exp (-(1 / M)) := by
        have h1 : (1 : ℝ) ≤ lev i := by exact_mod_cast hlev i
        have h2 : (m : ℝ) ≤ M := by exact_mod_cast hM
        rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity)
          (by positivity)]
        linarith only [h2, mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) M)]
      exact le_add_of_le_of_nonneg
        ((lowLevel hm low htv hstep (heig i) cost).trans
          (mul_le_mul_of_nonneg_right e (nonneg _ _ i)))
        (mul_nonneg (exp_pos _).le (nonneg _ _ i))
    · exact le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (nonneg _ _ i))
        ((mul_le_mul_of_nonneg_right (highLevel ha hva high)
          (pow_nonneg (heig i) _)).trans_eq (mul_assoc ..))
  have combined := Finset.sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at combined
  linarith only [combined, mul_le_mul_of_nonneg_left hold (exp_pos (-(1 / M))).le,
    exp_pos (-(((a : ℝ) - v) * t / (4 * a)))]

/-- Lines 1625–1637. The exponent m is the current power. -/
def nextSize (β : ℝ) (m t : ℕ) : ℕ := ⌈(1 + β / (m + 1)) * t⌉₊

def auxSize (β : ℝ) (m t : ℕ) : ℕ := t + ⌊((β + 1 / 100000) * t) / (m + 1)⌋₊

/-- Rounding the two sizes leaves a linear gap in the high-level estimate. -/
lemma rounding (ht : 10 ^ 16 ≤ (t : ℝ)) (hm : m < 1024)
    (hb : 0 ≤ β) (hB : β ≤ 17 / 400) :
    t ≤ nextSize β m t ∧
    (m : ℝ) * ((nextSize β m t : ℝ) - t) ≤ 9 / 200 * t ∧
    (auxSize β m t : ℝ) ≤ 2 * t ∧
    (t : ℝ) / 102400000 - 2 ≤ (auxSize β m t : ℝ) - nextSize β m t := by
  have tp := Nat.cast_nonneg (α := ℝ) t
  have mp := Nat.cast_nonneg (α := ℝ) m
  have hM : (m : ℝ) + 1 ≤ 1024 := by exact_mod_cast (show m + 1 ≤ 1024 by omega)
  have np : 0 < (m : ℝ) + 1 := by positivity
  have lo : (1 + β / (m + 1)) * t ≤ (nextSize β m t : ℝ) := Nat.le_ceil _
  have up : (nextSize β m t : ℝ) < (1 + β / (m + 1)) * t + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have sep : (1 + β / (m + 1)) * t = (t : ℝ) + β * t / (m + 1) := by ring
  rw [sep] at lo up
  have before : (t : ℝ) ≤ nextSize β m t :=
    le_trans (le_add_of_nonneg_right (by positivity)) lo
  have hbt := mul_le_mul_of_nonneg_right hB tp
  have flo : (t : ℝ) + ((β + 1 / 100000) * t) / (m + 1) <
      (auxSize β m t : ℝ) + 1 := by
    rw [auxSize, Nat.cast_add, add_assoc]
    exact add_lt_add_right (Nat.lt_floor_add_one _) _
  have fup : (auxSize β m t : ℝ) ≤ (t : ℝ) + ((β + 1 / 100000) * t) / (m + 1) := by
    rw [auxSize, Nat.cast_add]
    exact add_le_add_right (Nat.floor_le (by positivity)) _
  refine ⟨Nat.cast_le.mp before, ?_, ?_, ?_⟩
  · have h : ((nextSize β m t : ℝ) - t - 1) * (m + 1) ≤ β * t :=
      (le_div_iff₀ np).mp (by linarith only [up])
    linarith only [h, hbt, before, hM, ht]
  · have d : ((β + 1 / 100000) * t) / (m + 1) ≤ (t : ℝ) := by
      rw [div_le_iff₀ np]
      linarith only [hbt, tp, mul_nonneg tp mp]
    linarith only [fup, d]
  · have d : β * t / (m + 1) + (t : ℝ) / 102400000 ≤
        ((β + 1 / 100000) * t) / (m + 1) := by
      field_simp
      linarith only [hM]
    linarith only [up, d, flo]

/-- Make the error term in line 1687 uniform over all 1023 steps. -/
lemma highError (ht : 10 ^ 16 ≤ (t : ℝ)) (hL : 10 ^ 11 ≤ L)
    (ha : 0 < a) (hA : (a : ℝ) ≤ 2 * t)
    (hgap : (t : ℝ) / 102400000 - 2 ≤ (a : ℝ) - v) :
    exp (-(((a : ℝ) - v) * t / (4 * a))) * (144 * exp (2 * a / L)) ≤ 1 / 8192 := by
  have lp : 0 < L := by linarith only [hL]
  have h₁ : ((a : ℝ) - v) / 8 ≤ ((a : ℝ) - v) * t / (4 * a) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have d : 0 ≤ (a : ℝ) - v := by linarith only [ht, hgap]
    linarith only [mul_le_mul_of_nonneg_right hA d]
  have h₂ : 2 * (a : ℝ) / L ≤ 4 * (t : ℝ) / 10 ^ 11 := by
    rw [div_le_div_iff₀ lp (by norm_num)]
    linarith only [hA, mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) t)]
  let d := ((a : ℝ) - v) * t / (4 * a) - 2 * a / L
  have big : 1179648 ≤ d := by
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


/-- Paper, lines 1681–1689. A finite, uniform version of the improvement
from the auxiliary square-average bound. -/
theorem powerStep (hlev : ∀ i, 1 ≤ lev i) (heig : ∀ i, 0 ≤ eig i)
    (ht : 10 ^ 16 ≤ (t : ℝ)) (hL : 10 ^ 11 ≤ L)
    (hm : 1 ≤ m) (hM : m < 1024) (hb : 0 ≤ β) (hB : β ≤ 17 / 400)
    (hold : trace lev eig t m ≤ 3 / 2)
    (haux : trace lev eig (auxSize β m t) (m+1) ≤ 144 * exp (2 * auxSize β m t / L)) :
    trace lev eig (nextSize β m t) (m+1) ≤ 3 / 2 - 1 / 4096 := by
  obtain ⟨htv, step, hA, gap⟩ := rounding ht hM hb hB
  have hva : nextSize β m t ≤ auxSize β m t := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [gap, ht]
  have ht' : 0 < t := (Nat.cast_pos (α := ℝ)).mp (by linarith only [ht])
  have ha := ht'.trans_le (htv.trans hva)
  have short := shorten hlev heig hm hM.le htv hva ha (by linarith only [step, Nat.cast_nonneg (α := ℝ) t]) hold
  have err := highError ht hL ha hA gap
  have const : exp (-(1 / 1024)) ≤ 1024 / 1025 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp (1 / 1024)]
  have small := (mul_le_mul_of_nonneg_left haux
    (exp_pos (-(((auxSize β m t : ℝ) - nextSize β m t) * t / (4 * auxSize β m t)))).le).trans err
  linarith only [short, const, small]

/-- All powers 2 through 1024 improve the initial trace by an absolute amount.
The auxiliary trace estimates are the input from the square averages. -/
theorem powerBlock (hlev : ∀ i, 1 ≤ lev i) (heig : ∀ i, 0 ≤ eig i)
    (sizes : ℕ → ℕ) (ht : 10 ^ 16 ≤ (sizes 1 : ℝ)) (hL : 10 ^ 11 ≤ L)
    (hb : 0 ≤ β) (hB : β ≤ 17 / 400)
    (hs : ∀ r : ℕ, 1 ≤ r → r < 1024 → sizes (r+1) = nextSize β r (sizes r))
    (hinit : trace lev eig (sizes 1) 1 ≤ 3 / 2)
    (haux : ∀ r : ℕ, 1 ≤ r → r < 1024 →
      trace lev eig (auxSize β r (sizes r)) (r+1) ≤
        144 * exp (2 * auxSize β r (sizes r) / L))
    (hm : 2 ≤ m) (hM : m ≤ 1024) :
    trace lev eig (sizes m) m ≤ 3 / 2 - 1 / 4096 := by
  have go (r : ℕ) (hr : 1 ≤ r) (hR : r ≤ 1024) :
      10 ^ 16 ≤ (sizes r : ℝ) ∧ trace lev eig (sizes r) r ≤ 3 / 2 ∧
        (2 ≤ r → trace lev eig (sizes r) r ≤ 3 / 2 - 1 / 4096) := by
    induction r, hr using Nat.le_induction with
    | base => exact ⟨ht, hinit, fun h => by omega⟩
    | succ r hr ih =>
      obtain ⟨big, old, _⟩ := ih (by omega)
      have step := powerStep hlev heig big hL hr hR hb hB old (haux r hr hR)
      have up := (rounding big hR hb hB).1
      rw [hs r hr hR]
      exact ⟨big.trans (Nat.cast_le.mpr up), step.trans (by norm_num), fun _ => step⟩
  exact (go m (by omega) hM).2.2 hm


section Auxiliary

variable {n ρ p z : ℝ} {s : ℕ}

/-- The two possible exceptional terms in the estimate of twisted traces,
paper, line 1669. -/
def envelope (n ρ x p : ℝ) (a j h : ℕ) : ℝ :=
  1 + n ^ (ρ * j - 249 / 500 * x * h) + p * n ^ ((a : ℝ) - 249 / 500 * x * h)

/-- The floor in h₀ loses less than m+1 after clearing denominators. This
bound works for both the original and the enlarged range of ρ, line 2153. -/
lemma saving (ht : 10 ^ 16 ≤ (t : ℝ)) (hm : m < 1024)
    (hr : 0 ≤ ρ) (hR : ρ ≤ 573 / 1000) (hx : 21 / 2000 ≤ x)
    (hb0 : 0 ≤ β) (hb : ρ * β ≤ 497 / 1000 * x) :
    ρ * ((auxSize β m t - t : ℕ) : ℝ) ≤
      249 / 500 * x * ((auxSize β m t / (m + 1) : ℕ) : ℝ) := by
  let a := auxSize β m t
  let j := a - t
  let h := a / (m + 1)
  have tp := Nat.cast_nonneg (α := ℝ) t
  have xp : 0 ≤ x := by linarith only [hx]
  have mp : 0 < (m : ℝ) + 1 := by positivity
  have hM : (m : ℝ) + 1 ≤ 1024 := by exact_mod_cast (show m + 1 ≤ 1024 by omega)
  have ta : t ≤ a := Nat.le_add_right _ _
  have th : t ≤ (m + 1) * h + (m + 1) := by
    have e : (m+1) * h + a % (m+1) = a := Nat.div_add_mod a (m + 1)
    have f := Nat.mod_lt a (show 0 < m + 1 by omega)
    omega
  have th' : (t : ℝ) ≤ (m + 1 : ℝ) * h + (m + 1 : ℝ) := by exact_mod_cast th
  have lo : 9999 / 10000 * (t : ℝ) ≤ (m + 1 : ℝ) * h := by
    linarith only [ht, th', hM]
  have ub : (j : ℝ) * (m + 1 : ℝ) ≤ (β + 1 / 100000) * t := by
    apply (le_div_iff₀ mp).mp
    simp only [j, a, auxSize, Nat.add_sub_cancel_left]
    exact Nat.floor_le (by positivity)
  have hcoef : ρ * (β + 1 / 100000) ≤ 311 / 625 * x := by
    linarith only [hb, hx, hR]
  apply le_of_mul_le_mul_right _ mp
  change ρ * (j : ℝ) * _ ≤ 249 / 500 * x * (h : ℝ) * _
  linarith only [mul_le_mul_of_nonneg_left ub hr, mul_le_mul_of_nonneg_left lo xp,
    mul_le_mul_of_nonneg_right hcoef tp, mul_nonneg xp tp]

/-- Evaluate D at the actual auxiliary size and h₀. -/
lemma envelope_le_three (ht : 10 ^ 16 ≤ (t : ℝ)) (hm : m < 1024)
    (hn : 1 ≤ n) (hr : 0 ≤ ρ) (hR : ρ ≤ 573 / 1000) (hx : 21 / 2000 ≤ x)
    (hb0 : 0 ≤ β) (hb : ρ * β ≤ 497 / 1000 * x)
    (ha : (auxSize β m t : ℝ) ≤ 1319 / 1000 * s)
    (hp : p ≤ n ^ (-(33 / 25 * (s : ℝ)))) :
    envelope n ρ x p (auxSize β m t) (auxSize β m t - t)
      (auxSize β m t / (m + 1)) ≤ 3 := by
  have xp : 0 ≤ x := by linarith only [hx]
  have np : 0 < n := by linarith only [hn]
  have fst := Real.rpow_le_one_of_one_le_of_nonpos hn
    (sub_nonpos.mpr (saving ht hm hr hR hx hb0 hb))
  have snd : p * n ^ ((auxSize β m t : ℝ) -
      249 / 500 * x * ((auxSize β m t / (m + 1) : ℕ) : ℝ)) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right hp (by positivity)).trans
    rw [← Real.rpow_add np]
    apply Real.rpow_le_one_of_one_le_of_nonpos hn
    linarith only [ha, Nat.cast_nonneg (α := ℝ) s, mul_nonneg xp
      (Nat.cast_nonneg (α := ℝ) (auxSize β m t / (m + 1)))]
  unfold envelope
  linarith only [fst,snd]

/-- The power (m+1)/m is at most two. We apply that comparison to the
upper bound on Z, which is at least one, even if Z itself is smaller. -/
lemma squareCost (hm : 1 ≤ m) (hl : 0 ≤ L) (hz : 0 ≤ z)
    (hub : z ≤ 12 * exp (a / L)) :
    z ^ (1 + 1 / (m : ℝ)) ≤ 144 * exp (2 * a / L) := by
  have mp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have e : 1 + 1 / (m : ℝ) ≤ 2 := by
    have h := (div_le_one (show 0 < (m : ℝ) by positivity)).mpr mp
    linarith only [h]
  have b : 1 ≤ 12 * exp (a / L) := by
    linarith only [one_le_exp (show 0 ≤ (a : ℝ) / L by positivity)]
  apply (Real.rpow_le_rpow hz hub (by positivity)).trans
  apply (Real.rpow_le_rpow_of_exponent_le b e).trans
  rw [Real.rpow_two, show 2 * (a : ℝ) / L = a / L + a / L by ring, exp_add]
  exact le_of_eq (by ring)

end Auxiliary


section SquareAverage

/-- The finite AM–GM inequality in the form used here. This is the
specialisation of Shared.LinearAlgebra.Means to the disjoint copies. -/
private lemma prodAverage (f : Fin (m+1) → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∏ i, f i ≤ ((∑ i, f i) / (m + 1 : ℝ)) ^ (m+1) := by
  have nz : m + 1 ≠ 0 := by omega
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ => ((m+1 : ℕ) : ℝ)⁻¹)
    f (fun i _ => by positivity) (by simp [sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ (by positivity)) (fun i _ => hf i)
  rw [Real.finsetProd_rpow univ f (fun i _ => hf i), ← mul_sum, inv_mul_eq_div] at h
  have p : 0 ≤ ∏ i, f i := prod_nonneg fun i _ => hf i
  have e := (Real.rpow_inv_natCast_pow p nz).symm.trans_le
    (pow_le_pow_left₀ (Real.rpow_nonneg p _) h (m+1))
  simpa only [Nat.cast_add, Nat.cast_one] using e

/-- A finite form of the square-average estimate, paper, lines 473–477.
Each column corresponds to one disjoint copy of the group. Each row
corresponds to one summand in the decomposition of an eigenspace. -/
theorem sumPowers (hm : 1 ≤ m) {y : ι → ℝ} {c : ι → Fin (m+1) → ℝ} {Z : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hc : ∀ i f, 0 ≤ c i f)
    (hrow : ∀ i, y i ^ m = ∏ f, c i f) (hcol : ∀ f, ∑ i, c i f ≤ Z) :
    ∑ i, y i ≤ Z ^ (1 + 1 / (m : ℝ)) := by
  let avg (i : ι) := (∑ f, c i f) / (m + 1 : ℝ)
  have mp : 0 < (m : ℝ) := by positivity
  have avgn (i : ι) : 0 ≤ avg i :=
    div_nonneg (sum_nonneg fun j _ => hc i j) (by positivity)
  have total : ∑ i, avg i ≤ Z := by
    unfold avg
    rw [← sum_div, sum_comm, div_le_iff₀ (by positivity)]
    apply (sum_le_sum (fun f (_ : f ∈ (univ : Finset (Fin (m+1)))) => hcol f)).trans_eq
    simp [mul_comm]
  have zp : 0 ≤ Z := (sum_nonneg fun i _ => avgn i).trans total
  have each (i : ι) (_ : i ∈ (univ : Finset ι)) : y i ≤ avg i * Z ^ (1 / (m : ℝ)) := by
    have localBound : avg i ≤ Z :=
      (single_le_sum (f := avg) (fun j _ => avgn j) (mem_univ i)).trans total
    apply (pow_le_pow_iff_left₀ (hy i) (mul_nonneg (avgn i)
      (Real.rpow_nonneg zp _)) (show m ≠ 0 by omega)).mp
    rw [hrow, mul_pow, one_div, Real.rpow_inv_natCast_pow zp (by omega : m ≠ 0)]
    apply (prodAverage _ (hc i)).trans
    change avg i ^ (m+1) ≤ _
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left localBound (pow_nonneg (avgn i) _)
  apply (sum_le_sum each).trans
  rw [← sum_mul, Real.rpow_one_add' zp (by positivity : 1 + 1 / (m : ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_right total (by positivity)

/-- In a tensor summand of dimension P the number of constituents on a
factor of dimension d is P/d. No assumption about the concentration of
the eigenvalues is needed. -/
theorem squareAverage (hm : 1 ≤ m) (w : ι → ℝ) (d : ι → Fin (m+1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i f, 0 < d i f) {Z : ℝ}
    (hZ : ∀ f, ∑ i, w i ^ m * ((∏ j, d i j) / d i f) ≤ Z) :
    ∑ i, w i ^ (m+1) * (∏ j, d i j) ≤ Z ^ (1 + 1 / (m : ℝ)) := by
  have P (i : ι) : 0 < ∏ j, d i j := prod_pos fun j _ => hd i j
  refine sumPowers hm (fun i => mul_nonneg (pow_nonneg (hw i) _) (P i).le)
    (fun i f => mul_nonneg (pow_nonneg (hw i) _) (div_nonneg (P i).le (hd i f).le)) ?_ hZ
  intro i
  rw [prod_mul_distrib, prod_const, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, mul_comm (m+1) m,
    pow_succ (∏ j, d i j), mul_div_cancel_right₀ _ (P i).ne']

end SquareAverage

end Six.WalkPower
