import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Integer enclosures for the logarithms in the diameter calculation
(short-conjugates.tex, lines 3211–3308). Extract the binary exponent, then
use the odd-power series with argument at most 1/3. Each term is rounded
down independently. All closed evaluations use ordinary kernel reduction.
-/

namespace Six.CostLog

private def term (x y i : ℕ) : ℕ :=
  let e := 2 * i + 1
  2000000000000000 * x ^ e / (e * y ^ e)

private def partialSum (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => partialSum x y i + term x y i

private def unitLog (a b : ℕ) := partialSum (a - b) (a + b) 16

/-- Lower bound for 10^15 times the logarithm of a positive ratio ≥ 1. -/
def lower (a b : ℕ) : ℕ :=
  let k := Nat.log2 (a / b)
  k * unitLog 2 1 + unitLog a (2 ^ k * b)

/-- Upper bound. Each use of the series loses at most 17 units. -/
def upper (a b : ℕ) : ℕ :=
  lower a b + 17 * (Nat.log2 (a / b) + 1)

private noncomputable def part (t : ℝ) (i : ℕ) :=
  2 * (1 / (2 * (i : ℝ) + 1)) * t ^ (2 * i + 1)

private lemma floor_bounds {n d : ℕ} (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧
      (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hd').2
    exact_mod_cast (Nat.div_mul_le_self n d)
  · apply (div_le_iff₀ hd').2
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self (n / d))).le

private lemma term_bounds {x y : ℕ} (hy : 0 < y) (i : ℕ) :
    (term x y i : ℝ) ≤ 1000000000000000 * part ((x : ℝ) / y) i ∧
      1000000000000000 * part ((x : ℝ) / y) i ≤ (term x y i : ℝ) + 1 := by
  let e := 2 * i + 1
  have hd : 0 < e * y ^ e := Nat.mul_pos (Nat.succ_pos _) (pow_pos hy _)
  have hid : 1000000000000000 * part ((x : ℝ) / y) i =
      ((2000000000000000 * x ^ e : ℕ) : ℝ) / ((e * y ^ e : ℕ) : ℝ) := by
    unfold part e
    push_cast
    rw [div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hid]
  exact floor_bounds hd

private lemma sum_bounds {x y : ℕ} (hy : 0 < y) (n : ℕ) :
    (partialSum x y n : ℝ) ≤ 1000000000000000 *
      ∑ i ∈ Finset.range n, part ((x : ℝ) / y) i ∧
    1000000000000000 * (∑ i ∈ Finset.range n, part ((x : ℝ) / y) i) ≤
      (partialSum x y n : ℝ) + n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, Nat.cast_add, Nat.cast_succ, Finset.sum_range_succ, mul_add]
    obtain ⟨h₁, h₂⟩ := term_bounds (x := x) hy n
    exact ⟨add_le_add ih.1 h₁, by linarith only [ih.2, h₂]⟩

private lemma tail_bounds {t s : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3)
    (hs : HasSum (part t) s) :
    0 ≤ s - ∑ i ∈ Finset.range 16, part t i ∧
    s - ∑ i ∈ Finset.range 16, part t i ≤ 1 / 1000000000000000 := by
  have ht' := (hasSum_nat_add_iff' 16).2 hs
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
    (by norm_num : (1:ℝ)/9 < 1)).mul_left (2 * (1/3 : ℝ)^33)
  constructor
  · exact hasSum_le (fun i => by unfold part; positivity) hasSum_zero ht'
  · refine (hasSum_le (fun i => ?_) ht' hg).trans (by norm_num)
    unfold part
    calc
      _ ≤ 2 * 1 * (1/3 : ℝ) ^ (2 * (i + 16) + 1) := by
          have hi : (1 : ℝ) / (2 * ((i + 16 : ℕ) : ℝ) + 1) ≤ 1 := by
            rw [div_le_iff₀ (by positivity)]
            have : (0:ℝ) ≤ ((i + 16 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
          gcongr
      _ = 2 * (1/3 : ℝ)^33 * (1/9 : ℝ)^i := by
          rw [show 2 * (i + 16) + 1 = 33 + 2 * i by omega, pow_add, pow_mul,
              show ((1/3:ℝ)^2) = 1/9 by norm_num]
          ring

private lemma unit_bounds {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) (hle' : a ≤ 2*b) :
    (unitLog a b : ℝ) ≤ 1000000000000000 * Real.log ((a : ℝ) / b) ∧
    1000000000000000 * Real.log ((a : ℝ) / b) ≤ (unitLog a b : ℝ) + 17 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hl : (b : ℝ) ≤ a := by exact_mod_cast hle
  have hu : (a : ℝ) ≤ 2*b := by exact_mod_cast hle'
  let t : ℝ := ((a - b : ℕ) : ℝ) / (a + b : ℕ)
  have ht : t = ((a : ℝ) - b) / ((a : ℝ) + b) := by
    rw [← Nat.cast_sub hle, ← Nat.cast_add]
  have ht0 : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1/3 := by
    rw [ht, div_le_iff₀ (by positivity)]
    linarith
  have hs : HasSum (part t) (Real.log ((a : ℝ) / b)) := by
    have h' := Real.hasSum_log_one_add (a := (a : ℝ) / b - 1) (by
      rw [sub_nonneg, le_div_iff₀ hb', one_mul]
      exact hl)
    have hden : 0 < (a : ℝ) / b - 1 + 2 := by
      have : 0 ≤ (a : ℝ) / b := by positivity
      linarith
    have ht' : ((a : ℝ) / b - 1) / ((a : ℝ) / b - 1 + 2) = t := by
      rw [ht]
      field_simp
      ring
    rw [ht', show 1 + ((a : ℝ) / b - 1) = (a : ℝ) / b by ring] at h'
    exact h'
  have hsum := sum_bounds (x := a - b) (y := a + b) (by omega) 16
  have htail := tail_bounds ht0 ht1 hs
  unfold t at htail
  unfold unitLog
  norm_num only [Nat.cast_ofNat] at hsum
  constructor
  · linarith only [hsum.1, htail.1]
  · linarith only [hsum.2, htail.2]

/-- All ratios at least one are admitted. No numerical assumptions about the
number of powers of two extracted, or about the logarithms, are needed. -/
theorem bounds {a b : ℕ} (hb : 0 < b) (hle : b ≤ a) :
    (lower a b : ℝ) / 1000000000000000 ≤ Real.log ((a : ℝ) / b) ∧
    Real.log ((a : ℝ) / b) ≤ (upper a b : ℝ) / 1000000000000000 := by
  let k := Nat.log2 (a / b)
  have hm : 0 < a / b := Nat.div_pos hle hb
  have hk : 2^k * b ≤ a := (Nat.le_div_iff_mul_le hb).1 (Nat.log2_self_le hm.ne')
  have hk' : a ≤ 2 * (2^k * b) := by
    rw [← mul_assoc, ← pow_succ']
    exact ((Nat.div_lt_iff_lt_mul hb).1 Nat.lt_log2_self).le
  have ha := hb.trans_le hle
  have hdiv : Real.log ((a : ℝ) / b) =
      (k : ℝ) * Real.log 2 + Real.log ((a : ℝ) / ((2^k * b : ℕ) : ℝ)) := by
    push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    ring
  have h₂ := unit_bounds (a := 2) (b := 1) (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h₂
  have h₁ := unit_bounds (by positivity) hk hk'
  have hz : 0 ≤ (k : ℝ) := by positivity
  rw [hdiv]
  change ((k * unitLog 2 1 + unitLog a (2 ^ k * b) : ℕ) : ℝ) / _ ≤ _ ∧
    _ ≤ ((k * unitLog 2 1 + unitLog a (2 ^ k * b) + 17 * (k + 1) : ℕ) : ℝ) / _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h₁ ⊢
  constructor
  · linarith only [h₁.1, mul_le_mul_of_nonneg_left h₂.1 hz]
  · linarith only [h₁.2, mul_le_mul_of_nonneg_left h₂.2 hz]

end Six.CostLog
