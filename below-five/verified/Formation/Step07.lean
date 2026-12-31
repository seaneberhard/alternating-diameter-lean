import Formation.Step06
import Improved.Scale
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CostTrainRow.lean -/
/-!
The fourteen rows of the training table, short-conjugates.tex lines 3102–3126
and 3148–3151. Entries are scaled by 1000, 1000, 100, 10000, 100, 1 respectively.
The final two fields give the rational value of the sampling rate a.
-/

namespace Six.CostTrainRow

/-- The two auxiliary rows start with the preceding mask as their driving
law. In the other rows the original short law remains the driving law. -/
noncomputable def priorLevel (c : ℝ) : ℝ :=
  if c < 1.39 then 1 else if c < 1.50 then 1.215 else 1.43

noncomputable def input (c : ℝ) (k : ℕ) := ⌊priorLevel c * k⌋₊
noncomputable def inputRadius (c s : ℝ) := if priorLevel c = 1 then 1 else s

noncomputable def z (c p : ℝ) : ℝ := min 0.0965 (0.19 * (priorLevel c + p - c))
noncomputable def y (c p : ℝ) : ℝ := priorLevel c + p - c + z c p
noncomputable def m (out : ℝ) : ℕ :=
  if out > 100 then 96 else 2 * ⌊0.999^2 * out^2 / 4.84⌋₊ - 2
noncomputable def gamma (c out : ℝ) : ℝ :=
  (1.105*c - priorLevel c + 0.0005) / m out
noncomputable def alpha (c p out : ℝ) : ℝ :=
  (0.4544 * z c p - 2 * gamma c out - 0.00002) / (2*p) - 0.0000025
noncomputable def a (c p out : ℝ) : ℝ := 0.9999 * alpha c p out

theorem sqrt_slack : 1 + Real.sqrt 2 < (2.42 : ℝ) := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Uniform bound on the longest test list from lines 3037–3040. -/
private theorem list_bound {N : ℕ} (h : N ≤ 17) :
    14 * 4.86 * (1.434 : ℝ) ^ (N + 205) < 10 ^ 120 := by
  have hpow : (1.434 : ℝ) ^ (N + 205) ≤ 2 ^ 222 :=
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.434)
      (by norm_num : (1.434:ℝ) ≤ 2) _).trans (pow_le_pow_right₀ (by norm_num)
        (show N + 205 ≤ 222 from Nat.add_le_add_right h 205))
  exact (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 14 * 4.86)).trans_lt
    (by norm_num)

structure Valid (b c s p out : ℝ) (N : ℕ) : Prop where
  two_p_le : 2 * p ≤ b
  b_hi : b ≤ 2
  c_sub_p : c - p < 0.99
  p_low : 0.5 ≤ p
  p_high : p < 0.90
  prev_low : 1 ≤ priorLevel c
  prev_eq : priorLevel c = 1 ∨ priorLevel c = b
  prev_high : priorLevel c ≤ c
  prior_half : p = 0.5 → priorLevel c = 1
  s_pos : 0 < s
  out_pos : 0 < out
  B_pos : 0 < b - 0.00001
  N_low : 10 ≤ N
  N_high : N ≤ 17
  list_lower : s ≤ 4.86 * 1.434 ^ N - 2.445
  list_upper : 14 * 4.86 * (1.434 : ℝ) ^ (N + 205) < 10 ^ 120
  z_low : 0.06 < z c p
  z_high : z c p < 0.097
  first_margin : 0.001 < 0.4755 * (y c p - 4*z c p) + 0.9755*z c p - 2*z c p
  second_margin : 0.001 < 0.4755 * (y c p - 2*z c p) - 2*z c p
  third_margin : 0.001 < 0.9755 * y c p - 0.500001*p - 2*z c p
  z_slack : 2*z c p + 0.0004 < 0.105 + 0.9755*z c p
  m_pos : 0 < m out
  rms : 2.415 * ((((m out : ℝ)/2) + 1)*(inputRadius c s)^2 + (m out : ℝ)/2) < 0.999^2 * out^2
  ordinary : 2 * ((((m out : ℝ)/2) + 1)*(inputRadius c s)^2 + (m out : ℝ)/2) < out^2
  gamma_low : 0.0001 < gamma c out
  gamma_high : gamma c out < 0.020
  alpha_low : 0.007 < alpha c p out
  alpha_high : alpha c p out < 0.045
  s_one : 1 ≤ s
  a_pos : 0 < a c p out

theorem Valid.input_bounds {b c s p out : ℝ} {N : ℕ} (r : Valid b c s p out N) (k : ℕ) :
    k ≤ input c k ∧ input c k ≤ ⌊b*k⌋₊ ∧ input c k ≤ ⌊c*k⌋₊ ∧ input c k ≤ 2*k := by
  have lim : priorLevel c ≤ b := by rcases r.prev_eq with h | h <;> linarith only [h,r.p_low,r.two_p_le]
  have kp : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  refine ⟨Nat.le_floor (le_mul_of_one_le_left kp r.prev_low),
    Nat.floor_mono (mul_le_mul_of_nonneg_right lim kp),
    Nat.floor_mono (mul_le_mul_of_nonneg_right r.prev_high kp),?_⟩
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  exact (Nat.floor_le (mul_nonneg (zero_le_one.trans r.prev_low) kp)).trans
    (mul_le_mul_of_nonneg_right (lim.trans r.b_hi) kp)

structure Row where
  b : ℕ
  c : ℕ
  s : ℕ
  p : ℕ
  out : ℕ
  N : ℕ
  A : ℕ
  D : ℕ
deriving DecidableEq

def rows : List Row :=
  [⟨1000, 1012, 300, 5000, 4400, 12, 20798930228967, 497500000000000⟩,
   ⟨1012, 1032, 4400, 5000, 4500, 12, 5205217916151, 130000000000000⟩,
   ⟨1032, 1065, 4500, 5000, 4600, 11, 538273403943, 14500000000000⟩,
   ⟨1065, 1090, 4600, 5000, 5000, 10, 4494033961659, 128500000000000⟩,
   ⟨1090, 1120, 5000, 5000, 6400, 10, 4566177793221, 140500000000000⟩,
   ⟨1120, 1145, 6400, 5000, 6000, 10, 3737746018017, 123500000000000⟩,
   ⟨1145, 1165, 6000, 5000, 3200, 10, 48171745677, 1750000000000⟩,
   ⟨1165, 1166, 3200, 5000, 1200, 10, 80906638527, 4375000000000⟩,
   ⟨1166, 1185, 1200, 5830, 1600, 10, 436730402289, 18020000000000⟩,
   ⟨1185, 1205, 1600, 5925, 1650, 10, 7304714607, 316000000000⟩,
   ⟨1205, 1215, 1650, 6025, 1450, 10, 5658510759, 269920000000⟩,
   ⟨1215, 1430, 1450, 6075, 15900, 10, 34991346071, 1620000000000⟩,
   ⟨1430, 1680, 15900, 7150, 175000, 12, 5677416747, 260000000000⟩,
   ⟨1680, 1305, 175000, 8400, 861, 17, 2850224949, 392000000000⟩]

theorem rows_length : rows.length = 14 := by decide

theorem rows_chain : (rows.zip rows.tail).all (fun uv =>
    uv.1.c == uv.2.b && uv.1.out == uv.2.s) = true := by
  decide +kernel

def check (b c s p out N A D : ℕ) : Bool :=
  decide ((⟨b,c,s,p,out,N,A,D⟩ : Row) ∈ rows)

private def Certified (r : Row) : Prop :=
  0 < r.D ∧ Valid (r.b/1000) (r.c/1000) (r.s/100) (r.p/10000) (r.out/100) r.N ∧
    a (r.c/1000) (r.p/10000) (r.out/100) = (r.A : ℝ) / r.D




private theorem row0 : Certified ⟨1000, 1012, 300, 5000, 4400, 12, 20798930228967, 497500000000000⟩ := by
  have hk : ⌊0.999^2 * (((4400 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 399 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row1 : Certified ⟨1012, 1032, 4400, 5000, 4500, 12, 5205217916151, 130000000000000⟩ := by
  have hk : ⌊0.999^2 * (((4500 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 417 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row2 : Certified ⟨1032, 1065, 4500, 5000, 4600, 11, 538273403943, 14500000000000⟩ := by
  have hk : ⌊0.999^2 * (((4600 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 436 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row3 : Certified ⟨1065, 1090, 4600, 5000, 5000, 10, 4494033961659, 128500000000000⟩ := by
  have hk : ⌊0.999^2 * (((5000 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 515 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row4 : Certified ⟨1090, 1120, 5000, 5000, 6400, 10, 4566177793221, 140500000000000⟩ := by
  have hk : ⌊0.999^2 * (((6400 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 844 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row5 : Certified ⟨1120, 1145, 6400, 5000, 6000, 10, 3737746018017, 123500000000000⟩ := by
  have hk : ⌊0.999^2 * (((6000 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 742 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row6 : Certified ⟨1145, 1165, 6000, 5000, 3200, 10, 48171745677, 1750000000000⟩ := by
  have hk : ⌊0.999^2 * (((3200 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 211 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row7 : Certified ⟨1165, 1166, 3200, 5000, 1200, 10, 80906638527, 4375000000000⟩ := by
  have hk : ⌊0.999^2 * (((1200 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 29 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row8 : Certified ⟨1166, 1185, 1200, 5830, 1600, 10, 436730402289, 18020000000000⟩ := by
  have hk : ⌊0.999^2 * (((1600 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 52 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row9 : Certified ⟨1185, 1205, 1600, 5925, 1650, 10, 7304714607, 316000000000⟩ := by
  have hk : ⌊0.999^2 * (((1650 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 56 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row10 : Certified ⟨1205, 1215, 1650, 6025, 1450, 10, 5658510759, 269920000000⟩ := by
  have hk : ⌊0.999^2 * (((1450 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 43 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row11 : Certified ⟨1215, 1430, 1450, 6075, 15900, 10, 34991346071, 1620000000000⟩ := by
  have hk : ⌊0.999^2 * (((15900 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 5212 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row12 : Certified ⟨1430, 1680, 15900, 7150, 175000, 12, 5677416747, 260000000000⟩ := by
  have hk : ⌊0.999^2 * (((175000 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 631483 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem row13 : Certified ⟨1680, 1305, 175000, 8400, 861, 17, 2850224949, 392000000000⟩ := by
  have hk : ⌊0.999^2 * (((861 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 15 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y, priorLevel, inputRadius, min_def]
  · norm_num [a, alpha, gamma, m, hk, z, priorLevel, min_def]

private theorem all_rows : ∀ r ∈ rows, Certified r := by
  simp only [rows, List.forall_mem_cons, List.not_mem_nil]
  exact ⟨row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, fun _ h => h.elim⟩

theorem sound {b c s p out N A D : ℕ} (ok : check b c s p out N A D = true) :
    Valid (b/1000) (c/1000) (s/100) (p/10000) (out/100) N ∧
    a (c/1000) (p/10000) (out/100) = (A : ℝ)/D := by
  unfold check at ok
  exact (all_rows _ (of_decide_eq_true ok)).2

theorem denom_pos {b c s p out N A D : ℕ} (ok : check b c s p out N A D = true) : 0 < D := by
  unfold check at ok
  exact (all_rows _ (of_decide_eq_true ok)).1

end Six.CostTrainRow
end

section
/- Six/MomentRates.lean -/
/-!
# Rounded exponents for the weaker mask estimate

The inequalities of paper lines 1559–1565 and 3102–3151 are proved here
from the checked training rows. We allow two units of rounding on h.
-/
noncomputable section
open Finset Real Babai Babai.Alt Six.MomentCheapRow
open scoped Classical
namespace Six.MomentRates

def price (n k q : ℕ) := (n:ℝ)^(-2*(q:ℝ)-0.0004*(k:ℝ))

structure Scale (n f i k h q : ℕ) : Prop where
  big : 200000 ≤ k
  room : 4*k ≤ n
  small : (k:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)
  huge : 10 ≤ (n:ℝ)^(1/100000:ℝ)
  fit : f ≤ n
  many : (n:ℝ)^(499999/1000000:ℝ) ≤ f
  i_le : i ≤ k
  q_bounds : 10000 ≤ (q:ℝ) ∧ (q:ℝ) ≤ 0.0975*k
  savings :
    2*(q:ℝ)+0.0004*k ≤ 0.4755*((h:ℝ)-4*q) + 0.9755*q ∧
    2*(q:ℝ)+0.0004*k ≤ 0.4755*((h:ℝ)-2*q) ∧
    2*(q:ℝ)+0.0004*k ≤ 0.9755*(h:ℝ) - 0.500001*i

variable {n f i k h q j b : ℕ}

open CostTrainRow in
theorem of_row {b c s p out : ℝ} {N : ℕ} (row : Valid b c s p out N)
    (big : 200000 ≤ k) (room : 8*k ≤ n)
    (small : 2*(k:ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (huge : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (fit : f ≤ n) (many : (n:ℝ)^(499999/1000000:ℝ) ≤ f)
    (ip : i = ⌊p * k⌋₊) (qz : q = ⌈z c p * k⌉₊)
    (len : (i:ℝ) + j + q ≤ c*k) (hj : h+j=input c k) :
    Scale n f i (input c k) h q := by
  have bk : 200000 ≤ (k:ℝ) := by exact_mod_cast big
  have kp : 0 < (k:ℝ) := by linarith only [bk]
  have pp : 0 ≤ p := by linarith only [row.p_low]
  have i1 : (i:ℝ) ≤ p*k := by rw [ip]; exact Nat.floor_le (by positivity)
  have i2 : p*k < (i:ℝ)+1 := by rw [ip]; exact Nat.lt_floor_add_one _
  have q1 : z c p * k ≤ q := by rw [qz]; exact Nat.le_ceil _
  have q2 : (q:ℝ) < z c p * k + 1 := by
    rw [qz]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith only [row.z_low]) kp.le)
  obtain ⟨start,_,_,stop⟩ := row.input_bounds k
  have lower : (k:ℝ) ≤ input c k := by exact_mod_cast start
  have upper : (input c k:ℝ) ≤ 2*k := by exact_mod_cast stop
  have y1 : y c p * k ≤ (h:ℝ) + 2 := by
    have he : (h:ℝ) + j = input c k := by exact_mod_cast hj
    have below : priorLevel c * k < (input c k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold y
    linarith only [i2,q1,len,he,below]
  have il : i ≤ k := Nat.cast_le (α:=ℝ) |>.mp (i1.trans
    (mul_le_of_le_one_left kp.le (by linarith only [row.p_high])))
  refine ⟨big.trans start,by omega,upper.trans small,huge,fit,many,il.trans start,⟨?_,?_⟩,⟨?_,?_,?_⟩⟩
  · linarith only [bk,q1,mul_lt_mul_of_pos_right row.z_low kp]
  · linarith only [bk,lower,q2,mul_lt_mul_of_pos_right row.z_high kp]
  · linarith only [bk,upper,q2,y1,mul_lt_mul_of_pos_right row.first_margin kp]
  · linarith only [bk,upper,q2,y1,mul_lt_mul_of_pos_right row.second_margin kp]
  · linarith only [bk,upper,i1,q2,y1,mul_lt_mul_of_pos_right row.third_margin kp]

namespace Scale
variable (s : Scale n f i k h q)
include s

theorem one : 1 ≤ (n:ℝ) := by
  have := s.big
  have := s.room
  exact_mod_cast (show 1 ≤ n by omega)

theorem pos : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one s.one

theorem fpos : 0 < f :=
  Nat.cast_pos.mp ((rpow_pos_of_pos s.pos _).trans_le s.many)

theorem squareScale : MomentWideArrow.Scale n k q := by
  have x : 0 ≤ (n:ℝ)^(244/10000:ℝ) := by positivity
  exact ⟨Nat.one_le_cast.mp s.one,s.huge,by linarith only [s.small,x],
    by linarith only [s.small,s.q_bounds.2,x]⟩

private theorem width : 8*(k:ℝ) ≤ (n:ℝ)^(2441/100000:ℝ) := by
  refine (mul_le_mul ((by norm_num : (8:ℝ) ≤ 10).trans s.huge) s.small
    (by positivity) (by positivity)).trans ?_
  rw [← rpow_add s.pos]
  exact rpow_le_rpow_of_exponent_le s.one (by norm_num)

theorem ratios :
    2*(i:ℝ)/f ≤ (n:ℝ)^(-(4755/10000:ℝ)) ∧
    2*(i:ℝ)/n ≤ (n:ℝ)^(-(9755/10000:ℝ)) ∧
    (n:ℝ)/f ≤ (n:ℝ)^(500001/1000000:ℝ) := by
  have hi : 2*(i:ℝ) ≤ (n:ℝ)^(2441/100000:ℝ) := by
    refine le_trans ?_ s.width
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr s.i_le, Nat.cast_nonneg (α:=ℝ) k]
  have hf := rpow_pos_of_pos s.pos (499999/1000000)
  refine ⟨?_,?_,?_⟩
  · refine (div_le_div₀ (by positivity) hi hf s.many).trans ?_
    rw [← rpow_sub s.pos]
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)
  · refine (div_le_div_of_nonneg_right hi s.pos.le).trans ?_
    rw [← Real.rpow_sub_one s.pos.ne']
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)
  · refine (div_le_div_of_nonneg_left s.pos.le hf s.many).trans ?_
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← rpow_sub s.pos]
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)

theorem probability_price {b : ℕ} (hb : b ≤ i) (high : h < b+2*q) :
    ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^(min h b) ≤ price n k q := by
  have np := s.pos
  unfold price
  rcases le_or_gt b h with small | large
  · rw [min_eq_right small, ← mul_pow, mul_comm ((n:ℝ)/f), div_mul_div_cancel₀ np.ne']
    refine (pow_le_pow_left₀ (by positivity) s.ratios.1 b).trans ?_
    rw [← rpow_mul_natCast np.le]
    have x : (h:ℝ) ≤ b+2*q := by exact_mod_cast high.le
    exact rpow_le_rpow_of_exponent_le s.one (by linarith only [x,s.savings.2.1])
  · rw [min_eq_left large.le]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) s.ratios.2.2 b)
      (pow_le_pow_left₀ (by positivity) s.ratios.2.1 h) (by positivity) (by positivity)).trans ?_
    rw [← rpow_mul_natCast np.le, ← rpow_mul_natCast np.le, ← rpow_add np]
    exact rpow_le_rpow_of_exponent_le s.one
      (by linarith only [Nat.cast_le (α:=ℝ) |>.mpr hb, s.savings.2.2])


theorem absorb :
    30*(2:ℝ)^i * price n k q ≤ (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
  have two : 2 ≤ (n:ℝ)^(1/100000:ℝ) := (by norm_num : (2:ℝ) ≤ 10).trans s.huge
  have thirty : 30 ≤ ((n:ℝ)^(1/100000:ℝ))^2 :=
    (by norm_num : (30:ℝ) ≤ 10^2).trans (pow_le_pow_left₀ (by norm_num) s.huge _)
  unfold price
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul thirty (pow_le_pow_left₀ (by norm_num) two i)
      (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [← pow_add, ← rpow_mul_natCast s.pos.le, ← rpow_add s.pos]
  have hk : 200000 ≤ (k:ℝ) := by exact_mod_cast s.big
  apply rpow_le_rpow_of_exponent_le s.one
  push_cast
  linarith only [hk, Nat.cast_le (α:=ℝ) |>.mpr s.i_le]



theorem eps_le : eps n k ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos s.one
  (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

theorem ratio (b : ℕ) : ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^b ≤ 1 := by
  rw [← mul_pow,mul_comm ((n:ℝ)/f),div_mul_div_cancel₀ s.pos.ne']
  exact pow_le_one₀ (by positivity) (s.ratios.1.trans
    (Real.rpow_le_one_of_one_le_of_nonpos s.one (by norm_num)))

theorem eps_sq : eps n k ^ 2 ≤ price n k q := by
  unfold eps price
  rw [← rpow_mul_natCast s.pos.le,Nat.cast_ofNat]
  exact rpow_le_rpow_of_exponent_le s.one
    (by linarith only [s.q_bounds.2,Nat.cast_nonneg (α:=ℝ) k])

theorem eps_saving : eps n k * saving n q ≤ price n k q := by
  unfold eps saving price
  rw [← rpow_add s.pos]
  exact rpow_le_rpow_of_exponent_le s.one
    (by linarith only [s.q_bounds.2,Nat.cast_nonneg (α:=ℝ) k])

theorem square_price {t : ℝ} (cond : t = eps n k ∨ (t = 1 ∧ h < b+4*q)) :
    ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^b * (t * saving n q) ≤ price n k q := by
  rcases cond with rfl|⟨rfl,high⟩
  · exact (mul_le_of_le_one_left (by unfold eps saving; positivity) (s.ratio b)).trans s.eps_saving
  rw [one_mul,← mul_pow,mul_comm ((n:ℝ)/f),div_mul_div_cancel₀ s.pos.ne']
  unfold saving price
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s.ratios.1 b)
    (by positivity)).trans ?_
  rw [← rpow_mul_natCast s.pos.le,← rpow_add s.pos]
  have x : (h:ℝ) ≤ b+4*q := by exact_mod_cast high.le
  exact rpow_le_rpow_of_exponent_le s.one (by linarith only [x,s.savings.1])

variable {Ω : Type} [Fintype Ω] {S : Ω → Finset (Fin i)} {a : Ω → ℝ}

theorem absolute_price (r : Absolute n h q S a)
    (M : Finset (Fin i)) {t : ℝ}
    (cond : t = eps n k ∨ (t = 1 ∧ h < M.card+4*q)) :
    ((n:ℝ)/f)^M.card * (t * (∑ v with M ⊆ S v, |a v|)) ≤ 3 * price n k q := by
  have tn : 0 ≤ t := by
    rcases cond with rfl|⟨rfl,_⟩
    · unfold eps; positivity
    exact zero_le_one
  rcases le_or_gt (M.card+2*q) h with mid|last
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (r.square M mid) tn)
      (by positivity : 0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (s.square_price cond) (by norm_num : (0:ℝ) ≤ 3))
  have hm : M.card ≤ i := by simpa using M.card_le_univ
  obtain ⟨T,hT,card⟩ := exists_subset_card_eq (min_le_right h M.card)
  have prob : (∑ v with M ⊆ S v, |a v|) ≤ (2*(i:ℝ)/n)^(min h M.card) * 3 := by
    rw [← card]
    refine le_trans ?_ (r.pins T (by omega))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, hT.trans (mem_filter.mp hv).2⟩
  have t1 : t ≤ 1 := cond.elim (fun he => he.trans_le s.eps_le) (fun he => he.1.le)
  have est := (mul_le_of_le_one_left (sum_nonneg fun _ _ => abs_nonneg _) t1).trans prob
  refine (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
  rw [← mul_assoc,mul_comm _ (3:ℝ)]
  exact mul_le_mul_of_nonneg_left (s.probability_price hm last) (by norm_num)

#print axioms absolute_price
#print axioms of_row
end Scale
end Six.MomentRates
end
end

section
/- Six/MomentCollect.lean -/
/-!
# Collecting short and long marked moments at weaker accuracy

Paper lines 1229–1243. Expand the exact kernel only after isolating
the error in the mask probabilities. The signed sum over both rows
in the short range uses the two independent discrepancies.
-/

noncomputable section
open Finset Real Six.MomentMarkers Six.MomentCheapRow Six.MomentRates
open scoped Classical
namespace Six.MomentCollect
variable {n f i k h q : ℕ} {Ω T Y : Type} [Fintype Ω] [Fintype Y]

private lemma exchange (hf : f ≤ n) (hi : 2*i ≤ n) (S : Ω → Finset (Fin i)) (a : Ω → ℝ) :
    (∑ v, a v * kernel n f i (S v).card) =
      ∑ M : Finset (Fin i), coeff n f i M.card * ∑ v with M ⊆ S v, a v := by
  calc
    _ = ∑ v, ∑ M : Finset (Fin i), if M ⊆ S v then coeff n f i M.card * a v else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, expansion hf hi, mul_comm, sum_mul]
      have e : (S v).powerset = univ.filter (fun M => M ⊆ S v) := by ext; simp
      rw [e]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun M _ => by rw [← sum_filter, mul_sum]



private theorem collect (s : MomentRates.Scale n f i k h q)
    (d : Ω → ℝ) (a : Ω → Ω → ℝ) (S : Ω → Ω → Finset (Fin i))
    (bound : ∀ M : Finset (Fin i), ((n:ℝ)/f)^M.card *
      |∑ w, d w * ∑ v with M ⊆ S w v, a w v| ≤ 9 * price n k q) :
    (∑ w, d w * ∑ v, a w v * kernel n f i (S w v).card) ≤
      2^i * ((((f:ℝ)/n)^i)^2 * (9 * price n k q)) := by
  have hi : 2*i ≤ n := by have := s.room; have := s.i_le; omega
  have card : ((univ : Finset (Finset (Fin i))).card : ℝ) = 2^i := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [exchange s.fit hi,mul_sum]
  rw [sum_comm,← card,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun M _ => ?_
  simp_rw [mul_left_comm (d _) (coeff _ _ _ _),← mul_sum]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (coeff_nonneg _ _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (coeff_scaled s.fit s.fpos hi M)
    (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound M) (sq_nonneg _)

private lemma weight (s : MomentRates.Scale n f i k h q)
    (d : Ω → ℝ) (a : Ω → Ω → ℝ) (S : Ω → Ω → Finset (Fin i))
    (mass : (∑ w, |d w|) ≤ 3) (rows : ∀ w, Absolute n h q (S w) (a w))
    (M : Finset (Fin i)) {t : ℝ} (cond : t = eps n k ∨ (t = 1 ∧ h < M.card+4*q)) :
    ((n:ℝ)/f)^M.card * (∑ w, |d w| * ∑ v with M ⊆ S w v, t * |a w v|) ≤
      9 * price n k q := by
  rw [mul_sum]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right mass
    (by unfold price; positivity : 0 ≤ 3 * price n k q)) (le_of_eq (by ring)))
  rw [sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.absolute_price (rows w) M cond) (abs_nonneg _)

private theorem aggregate (s : MomentRates.Scale n f i k h q)
    (d : Ω → ℝ) (a J : Ω → Ω → ℝ) (S : Ω → Ω → Finset (Fin i))
    (mass : (∑ w, |d w|) ≤ 3) (rows : ∀ w, Absolute n h q (S w) (a w))
    (low : ∀ M : Finset (Fin i), M.card+4*q ≤ h →
      |∑ w, d w * ∑ v with M ⊆ S w v, a w v| ≤ eps n k ^ 2 * (2*(i:ℝ)/n)^M.card)
    (mix : ∀ w v, |J w v - kernel n f i (S w v).card| ≤
        eps n k * kernel n f i (S w v).card) :
    (∑ w, d w * ∑ v, a w v * J w v) ≤
      (((f:ℝ)/n)^i)^2 * (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
  have ep : 0 ≤ eps n k := by unfold eps; positivity
  have tp : 0 ≤ price n k q := by unfold price; positivity
  have sign := collect s d a S (by
    intro M
    rcases le_or_gt (M.card+4*q) h with small|high
    · refine (mul_le_mul_of_nonneg_left (low M small)
        (by positivity : 0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul ((s.eps_sq).trans
        (le_mul_of_one_le_left tp (by norm_num : (1:ℝ) ≤ 9))) (s.ratio M.card)
        (by positivity) (by positivity) |>.trans_eq (mul_one _)
    have ht := weight s d a S mass rows M (t:=1) (Or.inr ⟨rfl,high⟩)
    simp only [one_mul] at ht
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _))
  have err := collect s (fun w => |d w|) (fun w v => eps n k * |a w v|) S (by
    intro M
    rw [abs_of_nonneg (sum_nonneg fun w _ => mul_nonneg (abs_nonneg _)
        (sum_nonneg fun v _ => mul_nonneg ep (abs_nonneg _)))]
    exact weight s d a S mass rows M (Or.inl rfl))
  refine le_trans ?_ ((add_le_add sign err).trans ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have t := mul_le_mul_of_nonneg_left (mix w v) (abs_nonneg (d w * a w v))
    rw [← abs_mul] at t
    have r := (le_abs_self _).trans t
    rw [abs_mul] at r
    linarith only [r]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left s.absorb (sq_nonneg _))
    nlinarith only [show 0 ≤ (2:ℝ)^i * ((((f:ℝ)/n)^i)^2 * price n k q) by positivity]



theorem restricted (s : MomentRates.Scale n f i k h q)
    (E : Finset T) (p : T → ℝ) (H : T → Ω → ℝ)
    (d : Ω → ℝ) (u : Ω → Y → ℝ) (shared : Ω → Ω → Finset (Fin i))
    (mass : (∑ v, |d v|) ≤ 3)
    (mix : ∀ v w, |joint E p H v w - kernel n f i (shared v w).card| ≤
      eps n k * kernel n f i (shared v w).card)
    (rows : ∀ w, Absolute n h q (fun v => shared v w)
       (fun v => d v * (∑ x, u v x * u w x)^4))
    (low : ∀ M : Finset (Fin i), M.card+4*q ≤ h →
      |∑ w, d w * ∑ v with M ⊆ shared v w, d v * (∑ x, u v x * u w x)^4| ≤
        eps n k ^ 2 * (2*(i:ℝ)/n)^M.card) :
    (∑ t ∈ E, p t * ∑ z, delta (fun v => d v * H t v) u z ^ 2) ≤
      (((f:ℝ)/n)^i)^2 * (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
  rw [delta_expansion]
  exact aggregate s d (fun w v => d v * (∑ x, u v x * u w x)^4)
    (fun w v => joint E p H v w) (fun w v => shared v w) mass rows low
    (fun w v => mix v w)

omit [Fintype Y] in
private theorem undo {j : ℕ} (r : Ω → Second n j) (ρ : Second n j)
    (d : Ω → ℝ) (u : Ω → Y → ℝ) (H : Ω → ℝ) (z : (Y × Y) × (Y × Y)) :
    delta (fun v => restrict r ρ d v * H v) u z =
      (n.descFactorial j : ℝ) * delta (fun v => if r v = ρ then d v * H v else 0) u z := by
  unfold delta
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : r v = ρ <;> simp [MomentMarkers.restrict,hv,mul_assoc]

theorem markers {j : ℕ} (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q)
    (hj : h+j = k)
    (E : Finset T) (p : T → ℝ) (V : T → Equiv.Perm (Fin n))
    (x : Ω → Fin i ↪ Fin n) (r : Ω → Second n j) (d : Ω → ℝ) (u : Ω → Y → ℝ)
    (mix : Soft k i E p V)
    (mass : ∀ ρ, (∑ v, |restrict r ρ d v|) ≤ 3)
    (rows : ∀ ρ w, Absolute n h q (fun v => shared (x v) (x w))
       (fun v => restrict r ρ d v * (∑ z, u v z * u w z)^4))
    (low : ∀ ρ, ∀ M : Finset (Fin i), M.card+4*q ≤ h →
      |∑ w, restrict r ρ d w * ∑ v with M ⊆ shared (x v) (x w),
        restrict r ρ d v * (∑ z, u v z * u w z)^4| ≤ eps n k ^ 2 * (2*(i:ℝ)/n)^M.card) :
    ((∑ ρ : Second n j, ∑ t ∈ E, p t * ∑ z,
      delta (fun v => if r v = ρ then d v * hit F (labels (x v)) (V t) else 0) u z ^ 2)
        / (n.descFactorial j : ℝ)) ≤
      (((F.card:ℝ)/n)^i / n.descFactorial j)^2 * (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
  have hn : 0 < (n.descFactorial j : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := s.room; omega))
  rw [div_le_iff₀ hn]
  have size : Fintype.card (Second n j) = n.descFactorial j := by
    unfold Second
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [mul_comm, ← size, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun ρ _ => ?_
  rw [card_univ, size, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  have est := restricted s E p (fun t v => hit F (labels (x v)) (V t))
    (restrict r ρ d) u (fun v w => shared (x v) (x w))
      (mass ρ) (mix.joint_kernel F x) (rows ρ) (low ρ)
  refine le_trans ?_ est
  apply le_of_eq
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [undo r ρ d u (fun v => hit F (labels (x v)) (V t)), mul_pow]

#print axioms markers
end Six.MomentCollect
end
end

section
/- Six/MomentCheap.lean -/
/-!
# The weak-precision marker estimate and the final product law

For the training rows of paper lines 3102–3151 use MomentRates.of_row.
The only accuracy assumptions are the two ordinary mixing estimates
of lines 1191–1204. This proves line 1219 and the trace saving of
lines 1584–1592 with the parameters of lines 2502–2505 and 3230.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading Babai.Alt.Reading.Thirteen
open Six.MomentTrace Six.MomentLayer Six.MomentFinish Six.PromoFibre
open Six.MomentCheapRow (eps)
open scoped Classical
namespace Six.MomentCheap
variable {n i j k q h : ℕ} {δ γ : Type}
  {B C E W : Finset (A n)} {μ : Babai.Law B}

theorem cheap (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q) (hj : h+j=k)
    (μ : Babai.Law B) (mask : Babai.Law E) (mix : μ.Mixes (Tuples n k) (eps n k))
    (hm : mask.Mixes (Tuples n (2*i)) (eps n k))
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    MomentWideTrace.Cheap k F P u μ mask := by
  have big := s.big
  have room := s.room
  have ii := s.i_le
  have fit : 2*k+2 ≤ n := by omega
  have l : MomentCheapRow.Laws μ (uniform n) k :=
    ⟨room,fit,mix,MomentSharp.exact_unif fit _ le_rfl⟩
  have hq : 1 ≤ q := Nat.one_le_cast (α:=ℝ) |>.mp (by linarith only [s.q_bounds.1])
  exact MomentCollect.markers F s hj E mask.weight (fun v : A n => v.val)
    (MomentCheapRow.X P) (fun v : A n => v⁻¹ • (cut i j P).2)
    (MomentCheapRow.diff μ (uniform n)) (MomentCheapRow.moved u)
    (MomentCheapRow.accurate_of_mixes hm (by omega))
    (fun ρ => MomentCheapRow.mass l _ ρ (by omega))
    (fun ρ w => MomentCheapRow.row l P ρ w hj hq s.squareScale s.q_bounds.2 hu norm off)
    (fun ρ M m => MomentPair.low l P ρ M (by omega) norm)

private lemma n_bound {f : ℕ} (s : MomentRates.Scale n f i k h q) : 10 ≤ (n:ℝ) :=
  by exact_mod_cast (show 10 ≤ n by have := s.big; have := s.room; omega)

theorem random_layer {lo hi U cost L a : ℝ}
    (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q) (hj : h+j=k)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (μ : Babai.Law B) (mask : Babai.Law E)
    (mix : μ.Mixes (Tuples n k) (eps n k))
    (hm : mask.Mixes (Tuples n (2*i)) (eps n k))
    (hw : W.Nonempty) (len : ∀ v ∈ B, ∀ x ∈ W, v*x ∈ C)
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.545 : ℝ))
    (data : ∀ P : Tuples n (i+j), Nonempty (Data W P F mask lo hi U cost L))
    (hcost : cost / W.card ≤ (n : ℝ) ^ (-0.99 * (q:ℝ)))
    (hlo : 0 < lo) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (price : L * (hi * (base n F.card i j * (n:ℝ)^(-0.4544*(q:ℝ)))) ≤ (lo*a)^2) :
    OnLayer (μ.product (Babai.Law.uniform hw) len) (i+j+q) a :=
  MomentWideTrace.random_layer F (n_bound s) s.huge hpref s.squareScale.length
    s.q_bounds.1 μ mask (fun P _ hu off norm => cheap F s hj μ mask mix hm P hu norm off)
    hw len hsep data hcost hlo hL ha price

variable [DecidableEq δ] [DecidableEq γ]

theorem joint_estimate
    (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q) (hj : h+j=k)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (hpref : ((i+j:ℕ):ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (μ : Babai.Law B) (mask : Babai.Law E) (W : Finset (A n)) (D : Finset δ)
    (hW : W.Nonempty) (hD : D.Nonempty)
    (keep : Tuples n j → A n → Finset δ)
    (code : Tuples n j → A n → A n × δ → γ)
    (hkeep : ∀ t v, v ∈ E → keep t v ⊆ D)
    (hrec : ∀ t v, v ∈ E → Recovers W (keep t v) (code t v))
    (hcount : ∀ t v, v ∈ E →
      (((W ×ˢ keep t v).image (code t v)).card : ℝ) + (D \ keep t v).card ≤
        (n:ℝ)^(-0.99*(q:ℝ)) * (W.card * (D.card : ℝ)))
    (hsep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val) : ℝ) ≤ (n : ℝ) ^ (0.545 : ℝ))
    (mix : μ.Mixes (Tuples n k) (eps n k))
    (hm : mask.Mixes (Tuples n (2*i)) (eps n k)) :
    meanSquare F P u μ mask W D keep code ≤
      base n F.card i j * (n:ℝ)^(-0.4544*(q:ℝ)) := by
  have room : j ≤ n := by have := s.room; omega
  have : Nonempty (Tuples n j) := ⟨Fin.castLEEmb room⟩
  have proj := projection (j:=j) W D mask hW hD
  have recip := PromoFibre.reciprocal W D E mask.weight (fun v _ => mask.weight_nonneg v)
    mask.sum_weight hW hD keep code hkeep hrec hcount
  refine MomentWideTrace.compare F P hu norm off (n_bound s) s.huge hpref
    s.squareScale.length s.q_bounds.1 μ mask (cheap F s hj μ mask mix hm P hu norm off)
    (trials (Tuples n j) E W D) (mass mask.weight W D) (fun t => t.2.1) Prod.fst
    ?_ proj (J W keep code) (fun t => t.2.2.1) ?_ ?_ recip
  · intro t _
    exact div_nonneg (div_nonneg (mask.weight_nonneg _) (by positivity)) (by positivity)
  · intro t ht
    exact mem_fibre W (keep t.1 t.2.1) (code t.1 t.2.1) t.2.2
      (mem_product.mp (mem_product.mp (mem_product.mp ht).2).2).1
  · intro t _ y hy y' hy' diff
    have sub : J W keep code t ⊆ W :=
      fibre_sub W (keep t.1 t.2.1) (code t.1 t.2.1) t.2.2
    exact hsep y (sub hy) y' (sub hy') diff

#print axioms cheap
#print axioms random_layer
#print axioms joint_estimate
end Six.MomentCheap
end
end

section
/- Six/MomentTraining.lean -/
/-!
# Finite batch parameters for a row of the final training table

See paper lines 783–795 and 3030–3040. The cost includes one dummy
record in addition to the exact second tuple and the retained records.
-/
noncomputable section
open Real Finset
namespace Six.MomentTraining

def C₁ : ℝ := 10^120

def lower (n f i j : ℕ) := MomentTrace.base n f i j / (2 * C₁ * C₁^i)

def upper (n f i j : ℕ) := 2 * MomentTrace.base n f i j

def width (n : ℕ) (c p out : ℝ) := (n:ℝ)^(2*CostTrainRow.alpha c p out + 0.000005)

def cost (n k j card : ℕ) (c p : ℝ) :=
  (card:ℝ) * (n:ℝ)^(-(c-p)*(k:ℝ)) * (n.descFactorial j : ℝ) + 1

theorem width_pow (n i : ℕ) (c p out : ℝ) :
    width n c p out ^ i = (n:ℝ)^((2*CostTrainRow.alpha c p out + 0.000005)*(i:ℝ)) :=
  (Real.rpow_mul_natCast (Nat.cast_nonneg n) _ i).symm

end Six.MomentTraining
end
end

section
/- Thirteen/Forecast.lean -/
/-!
# A prediction certificate for two masks, adapted from Improved.Partial

Only a constant fraction of correct labels is needed. The loss for
sampling them is exponential in the prefix length with a fixed base,
so it costs arbitrarily little in powers of n.
-/
noncomputable section
open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {s w H : ℝ} {T R : Type} {D : Finset T} {P : Tuples n p}

/-- The auxiliary array and output symbols may depend on B and F. -/
structure Forecast13 (B : Finset (A n)) (F : Finset (Fin n)) (s H w : ℝ) where
  Aux : Type
  Symbol : Type
  pool : Finset Aux
  ready : pool.Nonempty
  good : Aux → Finset (Fin n)
  code : A n → A n × Aux → Symbol
  choices : A n → Symbol → Fin n → Finset (Fin n)
  sub : ∀ d ∈ pool, good d ⊆ F
  often : 1/4096 ≤ (Law.uniform ready).prob (fun d => F.card ≤ 4096*(good d).card)
  recover : ∀ V ∈ B, Report.Recovers (B ×ˢ pool) (code V)
  price : ∀ V ∈ B, ((B ×ˢ pool).image (code V)).card * H ≤ (B ×ˢ pool).card * s
  width : ∀ V ∈ B, ∀ r ∈ (B ×ˢ pool).image (code V), ∀ i, ((choices V r i).card:ℝ) ≤ w
  correct : ∀ V ∈ B, ∀ x ∈ B, ∀ d ∈ pool, ∀ i ∈ good d,
    (x⁻¹).val (V.val i) ∈ choices V (code V (x,d)) i


namespace Forecast13
variable (r : Forecast13 B F s H w)

def ok (V : A n) (P : Tuples n p) (v : A n) (d : r.Aux) := pin (v⁻¹ • P) (r.good d) V

lemma reports (P : Tuples n p) {V : A n} (hv : V ∈ B) :
    Report.Lists (B ×ˢ r.pool) (r.code V) s H (r.ok V P) (observing P) (w^p) := by
  refine ⟨r.recover _ hv,r.price _ hv,?_⟩
  intro a ha v
  let z := V⁻¹ • (v⁻¹ • P)
  refine tuple_choices _ (fun j => r.choices V a (z j)) ?_ (fun _ => r.width V hv a ha _)
  intro y hy j
  let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
  let : DecidableEq (A n) := Classical.typeDecidableEq _
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨x,d⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨hc,hg⟩ := mem_filter.mp h
  obtain ⟨mem,e⟩ := mem_filter.mp hc
  obtain ⟨hw,hd⟩ := mem_product.mp mem
  rw [observed P V,← e]
  exact r.correct V hv x hw d hd (z j) (hg j)

end Forecast13
end Babai.Alt
end
end

section
/- Faster/Batch.lean -/
/-! Section 5. Sample a block of the prefix before revealing either record.
The good set is determined by the auxiliary data alone. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Thirteen
open Classical Overlap

variable {n k p : ℕ} {B : Finset (A n)} {μ : Law B}
  {F : Finset (Fin n)} {s w : ℝ}

/-- Compare the falling factorial with the full power without a loss
exponential in the block length. -/
lemma falling_lower {g : ℕ} (hg : 0 < (g:ℝ)) (pg : p ≤ g) :
    (1-(p:ℝ)^2/g)*(g:ℝ)^p ≤ slots g p := by
  let x := ((g:ℝ)-p)/g
  have sub : (p:ℝ) ≤ g := Nat.cast_le.mpr pg
  have xp : 0 ≤ x := div_nonneg (sub_nonneg.mpr sub) hg.le
  have e : 1-(p:ℝ)^2/g = 1+(p:ℝ)*(x-1) := by
    unfold x
    field_simp
    ring
  have bern := one_add_mul_le_pow (show -2 ≤ x-1 by linarith only [xp]) p
  rw [add_sub_cancel,← e] at bern
  refine (mul_le_mul_of_nonneg_right bern (pow_nonneg hg.le _)).trans ?_
  rw [← mul_pow,show x*g = (g:ℝ)-p from div_mul_cancel₀ _ hg.ne']
  have low : (g:ℝ)-p ≤ ((g+1-p:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show g ≤ (g+1-p)+p by omega)
  refine (pow_le_pow_left₀ (sub_nonneg.mpr sub) low p).trans ?_
  unfold slots
  exact_mod_cast Nat.pow_sub_le_descFactorial g p

/-- A subset of at least a 4096th of F costs a factor of 4096^p.
The block probability includes the full relative error of the k-law. -/
lemma good_pin (hk : k+2 ≤ n) (hk1 : 100000 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hi : 2*p ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (P : Tuples n p) (G : Finset (Fin n)) (hd : F.card ≤ 4096*G.card) :
    (1/2:ℝ)*((F.card:ℝ)/(4096*n))^p ≤ μ.prob (pin P G) := by
  have kn : 100000 ≤ (k:ℝ) := by exact_mod_cast hk1
  have pk : (p:ℝ) ≤ k := Nat.cast_le.mpr (by omega)
  have fraction : (F.card:ℝ) ≤ 4096*G.card := by exact_mod_cast hd
  have cube : (k:ℝ)^3 ≤ F.card := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) small 3).trans (le_trans ?_ hf)
    rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num)
  have budget : 4*(p:ℝ)^2 ≤ G.card := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) pk 2,fraction,cube,
      mul_le_mul_of_nonneg_right (show 16384 ≤ (k:ℝ) by linarith only [kn]) (sq_nonneg (k:ℝ))]
  have gp : 0 < (G.card:ℝ) := by
    linarith only [fraction,cube,pow_pos (show 0 < (k:ℝ) by linarith only [kn]) 3]
  have pg : p ≤ G.card := by
    have b : 4*p^2 ≤ G.card := by exact_mod_cast budget
    nlinarith
  have keep : (3/4:ℝ)*(G.card:ℝ)^p ≤ slots G.card p := by
    refine le_trans ?_ (falling_lower gp pg)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have cost : (p:ℝ)^2/G.card ≤ 1/4 := (div_le_iff₀ gp).mpr (by linarith only [budget])
    linarith only [cost]
  have sp := slots_pos (show p ≤ n by omega)
  have he : precision n k ≤ 1/100 := precision_small (by omega) (by omega)
  have low : ((F.card:ℝ)/(4096*n))^p ≤ (G.card:ℝ)^p * (slots n p)⁻¹ := by
    rw [← div_div,div_pow,div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [fraction]) p)
      (inv_anti₀ sp (slots_le n p)) (by positivity) (by positivity)
  refine le_trans ?_ (pin_cost P G (marginal hm hk (by omega))).1
  rw [mul_left_comm (slots G.card p)]
  refine (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right keep (inv_nonneg.mpr sp.le))
    (show 0 ≤ 1-precision n k by linarith only [he]))
  rw [mul_assoc (3/4:ℝ),← mul_assoc (1-precision n k)]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

/-- The event concerns only the fresh auxiliary data at each fixed v. -/
theorem lower_one (r : Forecast13 B F s (B.card:ℝ) w) (P : Tuples n p)
    (hk : k+2 ≤ n) (hk1 : 100000 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (hi : 2*p ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (v : A n) :
    (1/8192:ℝ)*((F.card:ℝ)/(4096*n))^p ≤
      μ.mean (fun V => (Law.uniform r.ready).prob (r.ok V P v)) := by
  let law := Law.uniform r.ready
  let t (d : r.Aux) := μ.prob (pin (v⁻¹ • P) (r.good d))
  let a := (1/2:ℝ)*((F.card:ℝ)/(4096*n))^p
  have lower (d : r.Aux) (_ : d ∈ r.pool) (hd : F.card ≤ 4096*(r.good d).card) : a ≤ t d :=
    good_pin hk hk1 small hf hi hm _ _ hd
  have avg := law.markov (f:=t) (fun _ _ => μ.prob_nonneg _) lower
  refine le_trans ?_
    ((mul_le_mul_of_nonneg_left r.often (by positivity)).trans (avg.trans_eq ?_))
  · unfold a; exact le_of_eq (by ring)
  exact law.swap μ (fun d V => bit (pin (v⁻¹ • P) (r.good d) V))

/-- Keep the law and event accessible by definition, also after merging. -/
def oneBatch13 (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk1 : 100000 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hf : (n:ℝ)^(499/1000:ℝ) ≤ F.card) (_lf : 4*k ≤ F.card)
    (r : Forecast13 B F s (B.card:ℝ) w) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hi : 2*p ≤ k) (P : Tuples n p) :
    Batch B P ((1/8192:ℝ)*((F.card:ℝ)/(4096*n))^p)
      (2*chargePins n F.card p) (2*(chargePins n F.card p)^2) s (w^p) where
  Index := A n
  D := B
  law := μ
  E V v := pin P (movedSet V F) v
  Aux := r.Aux
  Symbol := r.Symbol
  pool := r.pool
  ready := r.ready
  ok V := r.ok V P
  code := r.code
  lower := lower_one r P hk hk1 small hf hi hm
  upper v := by
    have eq : (fun V => pin P (movedSet V F) v) = pin (v⁻¹ • P) F :=
      funext fun V => propext (moved_pin V v F P)
    rw [eq]
    exact pin_upper (by omega) (by omega) _ _ (marginal hm hk (by omega))
      (by linarith [half_precision hk (by omega)])
  joint := by
    have many : (n:ℝ)^(47/100:ℝ) ≤ F.card :=
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1 ≤ n))
        (by norm_num : (47/100:ℝ) ≤ 499/1000)).trans hf
    exact pin_twice hk large hi hm F many P
  valid V _ v d hd ok := (moved_pin V v F P).mpr fun z => r.sub d hd (ok z)
  reports _ hV := r.reports P hV
  pos := by
    unfold chargePins
    exact ⟨by positivity,by positivity,by positivity,hs,by positivity⟩

end Babai.Alt.Reading.Thirteen
end
end

section
/- Six/PromoPins.lean -/
/-! Two independent masks and the first-block success event, paper.tex
781–798 and 3076. -/

noncomputable section
namespace Six.PromoPins

open Real Finset Babai Babai.Alt Babai.Alt.Reading.Thirteen
open Six.MomentTrace Six.MomentTraining Six.MomentCheapRow
open scoped Classical

set_option maxHeartbeats 200000

variable {n i j k h q : ℕ} {F : Finset (Fin n)} {E : Finset (A n)}
  {ν : Babai.Law E}


private theorem eps_quarter (s : MomentRates.Scale n F.card i k h q) :
    eps n k ≤ 1/4 := by
  have bk : (200000:ℝ) ≤ k := by exact_mod_cast s.big
  have n4 : (4:ℝ) ≤ n := by
    exact_mod_cast (show 4 ≤ n by have := s.big; have := s.room; omega)
  calc
    _ ≤ (n:ℝ)^(-(1:ℝ)) := rpow_le_rpow_of_exponent_le s.one (by linarith only [bk])
    _ ≤ _ := by rw [rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) n4

private theorem enough (s : MomentRates.Scale n F.card i k h q) :
    4 * (i:ℝ)^2 * C₁ ≤ F.card := by
  have hi : (i:ℝ) ≤ (n:ℝ)^(244/10000:ℝ) := (Nat.cast_le.mpr s.i_le).trans s.small
  calc
    _ ≤ ((n:ℝ)^(244/10000:ℝ))^2 * ((n:ℝ)^(1/100000:ℝ))^121 := by
      rw [mul_comm 4, mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi 2)
        ((by norm_num [C₁] : (4:ℝ)* C₁ ≤ 10^121).trans
          (pow_le_pow_left₀ (by norm_num) s.huge 121)) (by unfold C₁; positivity) (by positivity)
    _ ≤ _ := by
      rw [← rpow_mul_natCast s.pos.le, ← rpow_mul_natCast s.pos.le, ← rpow_add s.pos]
      exact (rpow_le_rpow_of_exponent_le s.one (by norm_num)).trans s.many

private theorem three {N : ℕ} (hp : 0 < (N:ℝ)) (hd : 4 * (i:ℝ)^2 ≤ N) :
    3/4 * (N:ℝ)^i ≤ slots N i := by
  have h : 4 * i^2 ≤ N := by exact_mod_cast hd
  refine le_trans ?_ (falling_lower hp (by nlinarith : i ≤ N))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hf : (i:ℝ)^2 / N ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith only [hd])
  linarith only [hf]

theorem lower_pin (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (Y : Tuples n i)
    (G : Finset (Fin n)) (hd : (F.card:ℝ) ≤ G.card * C₁) :
    ((F.card:ℝ)/n)^i / (2 * C₁^i) ≤ ν.prob (pin Y G) := by
  have big := s.big
  have room := s.room
  have ii := s.i_le
  have cp : 0 < C₁ := by norm_num [C₁]
  have gp : (0:ℝ) < G.card :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr s.fpos).trans_le hd) cp.le
  have allow : 4 * (i:ℝ)^2 ≤ G.card := le_of_mul_le_mul_right ((enough s).trans hd) cp
  have keep := three gp allow
  have sp := slots_pos (show i ≤ n by omega)
  have he := eps_quarter s
  refine le_trans ?_ (pin_cost Y G (Babai.Alt.marginal hm (by omega) (by omega))).1
  have hp := s.pos
  calc
    _ ≤ (1/2:ℝ) * ((G.card:ℝ)^i * (slots n i)⁻¹) := by
      rw [div_pow, show ((F.card:ℝ)^i / (n:ℝ)^i) / (2 * C₁^i) =
          1/2 * ((F.card:ℝ)^i / C₁^i * ((n:ℝ)^i)⁻¹) by field_simp]
      have h := pow_le_pow_left₀ (by positivity) hd i
      rw [mul_pow] at h
      have hf : (F.card:ℝ)^i / C₁^i ≤ (G.card:ℝ)^i := (div_le_iff₀ (by positivity)).mpr h
      have lo := mul_le_mul hf (inv_anti₀ sp (slots_le n i)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left lo (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (show (1/2:ℝ)*(G.card:ℝ)^i ≤ slots G.card i * (1-eps n k) from ?_) (inv_nonneg.mpr sp.le)
        |>.trans_eq (mul_assoc _ _ _))
      · exact le_rfl
      · refine le_trans ?_ (mul_le_mul keep (show (3:ℝ)/4 ≤ 1-eps n k by linarith only [he])
          (by norm_num) (by unfold slots; positivity))
        linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) G.card) i]

theorem upper_pin (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (Y : Tuples n i) :
    ν.prob (pin Y F) ≤ 2 * ((F.card:ℝ)/n)^i := by
  have big := s.big
  have room := s.room
  have ii := s.i_le
  have hf : 4*(i:ℝ)^2 ≤ F.card := le_trans (le_mul_of_one_le_right
    (by positivity) (by norm_num [C₁] : 1 ≤ C₁)) (enough s)
  have keep := three s.pos (hf.trans (Nat.cast_le.mpr s.fit))
  have sp := slots_pos (show i ≤ n by omega)
  have he := eps_quarter s
  have hp := s.pos
  refine (pin_cost Y F (Babai.Alt.marginal hm (by omega) (by omega))).2.trans ?_
  rw [← mul_assoc, ← div_eq_mul_inv, div_pow, ← mul_div_assoc, div_le_div_iff₀ sp (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (slots_le F.card i) (show 1 + eps n k ≤ 5/4 by linarith only [he])
      (by unfold eps; positivity) (by positivity)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left keep (by positivity))
  linarith only [mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) F.card) i)
    (pow_nonneg hp.le i)]

abbrev Mask (n j : ℕ) := A n × Tuples n j

def pass (G : Finset (Fin n)) (P : Tuples n (i+j)) (z : Mask n j) (v : A n) :=
  pin (v⁻¹ • (cut i j P).1) G z.1 ∧ v⁻¹ • (cut i j P).2 = z.2

lemma pass_iff (G : Finset (Fin n)) (P : Tuples n (i+j)) (z : Mask n j) (v : A n) :
    pass G P z v ↔ v⁻¹ • P ∈ MomentTrace.event G z.1 z.2 i := by
  simp only [pass, MomentTrace.event, mem_filter, mem_univ, true_and,
    MomentMarkers.labels, mem_map, forall_exists_index]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h',fun x l hl => ?_⟩
    rw [← hl]
    exact h l
  · rintro ⟨h,h'⟩
    exact ⟨fun l => h' _ l rfl, h⟩

variable (ν : Babai.Law E) (hj : j ≤ n)

def second (hj : j ≤ n) : Babai.Law (univ : Finset (Tuples n j)) :=
  Babai.Law.uniform ⟨Fin.castLEEmb hj,mem_univ _⟩

def masks (hj : j ≤ n) : Babai.Law (E ×ˢ (univ : Finset (Tuples n j))) :=
  ν.independent (second hj)

theorem project (f : A n → Tuples n j → ℝ) :
    (masks ν hj).mean (fun z => f z.1 z.2) =
      (∑ R : Tuples n j, ∑ v ∈ E, ν.weight v * f v R) / (n.descFactorial j:ℝ) := by
  refine (ν.swap (second hj) f).trans ?_
  simp_rw [ν.weighted]
  rw [div_eq_inv_mul, ← tuple_card]
  rfl

theorem pass_prob (P : Tuples n (i+j)) (G : Finset (Fin n)) (v : A n) :
    (masks ν hj).prob (fun z => pass G P z v) =
      ν.prob (pin (v⁻¹ • (cut i j P).1) G) / (n.descFactorial j:ℝ) := by
  rw [Babai.Law.prob, project ν hj (fun V R => bit (pass G P (V,R) v)), sum_comm,
    Babai.Law.prob, ν.weighted]
  refine congrArg (· / (n.descFactorial j:ℝ)) (sum_congr rfl fun V _ => ?_)
  rw [← mul_sum, sum_eq_single_of_mem (v⁻¹ • (cut i j P).2) (mem_univ _)]
  · simp [pass]
  · intro b _ hb
    simp [pass,Ne.symm hb,bit]

theorem lower_masks (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (P : Tuples n (i+j))
    {δ : Type} {G : Finset δ} (ready : G.Nonempty) (good : δ → Finset (Fin n))
    (often : 1 / C₁ ≤ (Babai.Law.uniform ready).prob
      (fun d => (F.card:ℝ) ≤ (good d).card * C₁)) (v : A n) :
    lower n F.card i j ≤
      (masks ν hj).mean (fun z => (Babai.Law.uniform ready).prob (fun d => pass (good d) P z v)) := by
  let dlaw := Babai.Law.uniform ready
  let f (d : δ) := (masks ν hj).prob (fun z => pass (good d) P z v)
  let a := ((F.card:ℝ)/n)^i / (2 * C₁^i) / (n.descFactorial j)
  have low (d) (_ : d ∈ G) (hd : (F.card:ℝ) ≤ (good d).card * C₁) : a ≤ f d := by
    dsimp only [f,a]
    rw [pass_prob]
    exact div_le_div_of_nonneg_right (lower_pin s hm _ _ hd) (by positivity)
  have ht := dlaw.markov (f:=f) (fun _ _ => (masks ν hj).prob_nonneg _) low
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left often
    (show 0 ≤ a by unfold a C₁; positivity)).trans (ht.trans_eq ?_))
  · unfold lower base a
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  · exact dlaw.swap (masks ν hj) (fun d z => bit (pass (good d) P z v))

theorem upper_masks (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (P : Tuples n (i+j)) (v : A n) :
    (masks ν hj).prob (fun z => pass F P z v) ≤ upper n F.card i j := by
  rw [pass_prob, upper,base, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (upper_pin s hm _) (by positivity)

#print axioms lower_masks
#print axioms upper_masks

/-- Restrict the successful draws to short masks, retaining the original
distribution for the event. -/
def Condition (ν : Babai.Law E) (i : ℕ) (usable : A n → Prop) : Prop :=
  ∀ Y T : Tuples n i, 0.001 * ν.prob (fun V => V • T = Y) ≤
    ν.prob (fun V => V • T = Y ∧ usable V)

lemma pin_short {usable : A n → Prop} (cond : Condition ν i usable)
    (Y : Tuples n i) (G : Finset (Fin n)) :
    0.001 * ν.prob (pin Y G) ≤ ν.prob (fun V => pin Y G V ∧ usable V) := by
  have eq (V : A n) : bit (pin Y G V ∧ usable V) =
      ∑ T ∈ trays i G, bit (V • T = Y ∧ usable V) := by
    by_cases hv : usable V
    · simpa only [hv,and_true] using bit_pin Y G V
    · simp [hv,bit]
  rw [Babai.Law.prob,Babai.Law.prob,ν.congr (fun V _ => eq V),
    ν.congr (fun V _ => bit_pin Y G V),
    ν.linear_sum _ (fun T V => bit (V • T = Y)),
    ν.linear_sum _ (fun T V => bit (V • T = Y ∧ usable V)), mul_sum]
  exact sum_le_sum fun T _ => cond Y T

theorem pass_short {usable : A n → Prop} (cond : Condition ν i usable)
    (P : Tuples n (i+j)) (G : Finset (Fin n)) (v : A n) :
    0.001 * (masks ν hj).prob (fun z => pass G P z v) ≤
      (masks ν hj).prob (fun z => pass G P z v ∧ usable z.1) := by
  conv_rhs => rw [Babai.Law.prob]
  rw [pass_prob,project ν hj (fun V R => bit (pass G P (V,R) v ∧ usable V)),sum_comm,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((pin_short ν cond _ _).trans_eq ?_) (by positivity)
  rw [Babai.Law.prob,ν.weighted]
  refine sum_congr rfl fun V _ => ?_
  rw [← mul_sum, sum_eq_single_of_mem (v⁻¹ • (cut i j P).2) (mem_univ _)]
  · simp [pass]
  · intro b _ hb
    simp [pass,Ne.symm hb,bit]

theorem lower_short (s : MomentRates.Scale n F.card i k h q)
    (hm : ν.Mixes (Tuples n (2*i)) (eps n k)) (P : Tuples n (i+j))
    {usable : A n → Prop} (cond : Condition ν i usable)
    {δ : Type} {G : Finset δ} (ready : G.Nonempty) (good : δ → Finset (Fin n))
    (often : 1000 / C₁ ≤ (Babai.Law.uniform ready).prob
      (fun d => (F.card:ℝ) ≤ (good d).card * C₁)) (v : A n) :
    lower n F.card i j ≤
      (masks ν hj).mean (fun z => (Babai.Law.uniform ready).prob (fun d => pass (good d) P z v ∧ usable z.1)) := by
  let dlaw := Babai.Law.uniform ready
  let f (d : δ) := (masks ν hj).prob (fun z => pass (good d) P z v ∧ usable z.1)
  let a := 0.001 * (((F.card:ℝ)/n)^i / (2 * C₁^i) / (n.descFactorial j))
  have low (d) (_ : d ∈ G) (hd : (F.card:ℝ) ≤ (good d).card * C₁) : a ≤ f d := by
    dsimp only [f,a]
    refine le_trans ?_ (pass_short ν hj cond P (good d) v)
    rw [pass_prob]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_right (lower_pin s hm _ _ hd) (by positivity)
  have ht := dlaw.markov (f:=f) (fun _ _ => (masks ν hj).prob_nonneg _) low
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left often
    (show 0 ≤ a by unfold a C₁; positivity)).trans (ht.trans_eq ?_))
  · unfold lower base a
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)
  · exact dlaw.swap (masks ν hj) (fun d z => bit (pass (good d) P z v ∧ usable z.1))


#print axioms lower_short

end Six.PromoPins
end
end

section
/- Six/PromoInsert.lean -/
/-!
The insertion prediction rule in paper.tex, lines 1966–1972 and 3028.
The candidate list consists of tuples, so repeated letters give distinct
positions. A permutation assigns each position its rank of revelation.
-/

noncomputable section
namespace Six.PromoInsert

open Finset Real
variable {h : ℕ} {α : Type*} [DecidableEq α]

/-- Candidate tuples agreeing at all positions of rank less than `k`. -/
def fibre (s : Finset (Fin h → α)) (a : Fin h → α) (σ : Equiv.Perm (Fin h)) (k : ℕ) :=
  s.filter fun u => ∀ j, (σ j).val < k → u j = a j

variable {s : Finset (Fin h → α)} {a : Fin h → α} {σ : Equiv.Perm (Fin h)}

theorem fibre_pos (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) (k : ℕ) :
    0 < ((fibre s a σ k).card : ℝ) := by
  have hm : a ∈ fibre s a σ k := mem_filter.mpr ⟨ha, fun _ _ => rfl⟩
  exact_mod_cast card_pos.mpr ⟨a, hm⟩

theorem fibre_zero (s : Finset (Fin h → α)) (a : Fin h → α) (σ : Equiv.Perm (Fin h)) :
    fibre s a σ 0 = s := by
  ext u
  simp [fibre]

theorem fibre_end (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) :
    fibre s a σ h = {a} := by
  ext u
  rw [mem_singleton, fibre, mem_filter]
  exact ⟨fun hu => funext fun j => hu.2 j (σ j).isLt,
    by rintro rfl; exact ⟨ha, fun _ _ => rfl⟩⟩

theorem fibre_step (s : Finset (Fin h → α)) (a : Fin h → α)
    (σ : Equiv.Perm (Fin h)) (i : Fin h) :
    (fibre s a σ (σ i).val).filter (fun u => u i = a i) =
      fibre s a σ ((σ i).val + 1) := by
  ext u
  simp only [fibre, mem_filter]
  constructor
  · rintro ⟨⟨hu, hbefore⟩, hi⟩
    refine ⟨hu, fun j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with heq | hlt
    · have hji := σ.injective (Fin.ext heq)
      exact hji.symm ▸ hi
    · exact hbefore j hlt
  · rintro ⟨hu, hbefore⟩
    exact ⟨⟨hu, fun j hj => hbefore j (Nat.lt_succ_of_lt hj)⟩,
      hbefore i (Nat.lt_succ_self _)⟩

variable [Fintype α]

/-- An empty conditional list uses the uniform distribution. -/
def conditional (s : Finset (Fin h → α)) (a : Fin h → α) (σ : Equiv.Perm (Fin h))
    (i : Fin h) (b : α) : ℝ :=
  let t := fibre s a σ (σ i).val
  if t.card = 0 then 1 / (Fintype.card α : ℝ)
  else ((t.filter fun u => u i = b).card : ℝ) / t.card

theorem conditional_true (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) (i : Fin h) :
    conditional s a σ i (a i) =
      ((fibre s a σ ((σ i).val + 1)).card : ℝ) / (fibre s a σ (σ i).val).card := by
  have hn : (fibre s a σ (σ i).val).card ≠ 0 := by
    exact_mod_cast (fibre_pos ha σ (σ i).val).ne'
  simp only [conditional, hn, ite_false, fibre_step]

theorem conditional_true_pos (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) (i : Fin h) :
    0 < conditional s a σ i (a i) := by
  rw [conditional_true ha]
  exact div_pos (fibre_pos ha σ _) (fibre_pos ha σ _)

/-- The conditional negative log probabilities telescope for every order. -/
theorem chain_loss (ha : a ∈ s) (σ : Equiv.Perm (Fin h)) :
    (∑ i, -log (conditional s a σ i (a i))) = log s.card := by
  let g : ℕ → ℝ := fun k => log (fibre s a σ k).card
  calc
    _ = ∑ r : Fin h, (g r.val - g (r.val + 1)) := by
      refine Fintype.sum_equiv σ _ _ fun i => ?_
      rw [conditional_true ha, log_div (fibre_pos ha σ _).ne' (fibre_pos ha σ _).ne', neg_sub]
    _ = ∑ k ∈ range h, (g k - g (k + 1)) :=
      Fin.sum_univ_eq_sum_range (fun k => g k - g (k + 1)) h
    _ = g 0 - g h := sum_range_sub' g h
    _ = _ := by simp [g, fibre_zero, fibre_end ha]

private def avg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i

private theorem avg_const {ι : Type*} [Fintype ι] [Nonempty ι] (x : ℝ) :
    avg (fun _ : ι => x) = x := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [avg, sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne']

private theorem sum_avg {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    (∑ i, avg (f i)) = avg (fun j => ∑ i, f i j) := by
  simp only [avg, ← mul_sum]
  rw [sum_comm]

private theorem avg_pos {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) : 0 < avg f := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr hc) (sum_pos (fun i _ => hf i) univ_nonempty)

private theorem neg_log_avg {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) : -log (avg f) ≤ avg (fun i => -log (f i)) := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : (∑ _ : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := f)
    (fun _ _ => (inv_pos.mpr hc).le) hw (fun i _ => hf i)
  simp only [smul_eq_mul, ← mul_sum] at hj
  simpa only [avg, sum_neg_distrib, mul_neg] using neg_le_neg hj

/-- Average over all revelation orders, then mix in `ε` of the uniform law. -/
def predict (s : Finset (Fin h → α)) (a : Fin h → α) (ε : ℝ) (i : Fin h) (b : α) : ℝ :=
  (1 - ε) * avg (fun σ => conditional s a σ i b) + ε / Fintype.card α

/-- The unobserved coordinate can be filled with any placeholder. -/
theorem predict_congr {a' : Fin h → α} {i : Fin h} (hprev : ∀ j, j ≠ i → a j = a' j)
    (s : Finset (Fin h → α)) (ε : ℝ) (b : α) :
    predict s a ε i b = predict s a' ε i b := by
  have heq (σ : Equiv.Perm (Fin h)) : fibre s a σ (σ i).val = fibre s a' σ (σ i).val := by
    apply filter_congr
    intro u _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [hprev j (by intro hji; subst j; exact lt_irrefl _ hj)]
  simp only [predict, conditional, heq]

theorem predict_floor (s : Finset (Fin h → α)) (a : Fin h → α) {ε : ℝ}
    (i : Fin h) (b : α) (hε : ε ≤ 1) : ε / Fintype.card α ≤ predict s a ε i b := by
  refine le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hε) ?_)
  unfold avg
  refine mul_nonneg (by positivity) (sum_nonneg fun σ _ => ?_)
  dsimp [conditional]
  split <;> positivity

/-- The log loss charged at one true position after smoothing and averaging. -/
private theorem loss_at (ha : a ∈ s) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (i : Fin h) :
    -log (predict s a ε i (a i)) ≤
      avg (fun σ => -log (conditional s a σ i (a i))) - log (1-ε) := by
  let f := fun σ => conditional s a σ i (a i)
  have hf : ∀ σ, 0 < f σ := fun σ => conditional_true_pos ha σ i
  have havg := avg_pos hf
  have hm := sub_pos.mpr hε₁
  have hle : (1 - ε) * avg f ≤ predict s a ε i (a i) :=
    le_add_of_nonneg_right (div_nonneg hε₀ (by positivity))
  have hl := neg_le_neg (log_le_log (mul_pos hm havg) hle)
  rw [log_mul hm.ne' havg.ne'] at hl
  exact hl.trans (by
    change -(log (1 - ε) + log (avg f)) ≤ avg (fun σ => -log (f σ)) - log (1-ε)
    linarith only [neg_log_avg hf])

/-- Equation (insertloss), paper.tex 1966–1972. The finite alphabet can be
the selected family of letters. Take `ε = 1 / n` and `U = ξ * E(r)`. -/
theorem insert_loss (hh : 0 < h) (ha : a ∈ s) {ε U : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hU : log s.card ≤ U) :
    (∑ i, -log (predict s a ε i (a i))) / h ≤ U / h - log (1-ε) := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hs := sum_le_sum (s := univ) (fun i _ => loss_at ha hε₀ hε₁ i)
  rw [sum_sub_distrib, sum_avg (fun i σ => -log (conditional s a σ i (a i))),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp_rw [chain_loss ha, avg_const] at hs
  rw [div_le_iff₀ hh', sub_mul, div_mul_cancel₀ _ hh'.ne']
  linarith only [hs, hU]

section
variable [Nonempty α]

theorem sum_conditional (s : Finset (Fin h → α)) (a : Fin h → α)
    (σ : Equiv.Perm (Fin h)) (i : Fin h) : (∑ b, conditional s a σ i b) = 1 := by
  let t := fibre s a σ (σ i).val
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases ht : t.card = 0
  · simp only [conditional, show (fibre s a σ (σ i).val).card = 0 from ht, ite_true,
      sum_const, card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hc.ne']
  · have heq : (∑ b : α, ((t.filter fun u => u i = b).card : ℝ)) = t.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise (s := t) (t := univ)
        (f := fun u => u i) (fun _ _ => mem_univ _)).symm
    have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht
    simp only [conditional, show (fibre s a σ (σ i).val).card ≠ 0 from ht, ite_false]
    rw [← sum_div, heq, div_self ht']

theorem sum_predict (s : Finset (Fin h → α)) (a : Fin h → α) (ε : ℝ) (i : Fin h) :
    (∑ b, predict s a ε i b) = 1 := by
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [predict, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [sum_avg (fun b σ => conditional s a σ i b)]
  simp_rw [sum_conditional, avg_const]
  rw [mul_div_cancel₀ _ hc.ne', mul_one, sub_add_cancel]

end
/-- Reindex all tuples by the same permutation of their positions. -/
def reorder {γ : Type*} (τ : Equiv.Perm (Fin h)) : Equiv.Perm (Fin h → γ) where
  toFun x j := x (τ j)
  invFun x j := x (τ.symm j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

private def reorderRank (τ : Equiv.Perm (Fin h)) : Equiv.Perm (Equiv.Perm (Fin h)) where
  toFun σ := τ.trans σ
  invFun σ := τ.symm.trans σ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

omit [Fintype α] in
theorem fibre_reorder (s : Finset (Fin h → α)) (a : Fin h → α)
    (τ σ : Equiv.Perm (Fin h)) (k : ℕ) :
    fibre (s.map (reorder τ).toEmbedding) (reorder τ a) (τ.trans σ) k =
      (fibre s a σ k).map (reorder τ).toEmbedding := by
  rw [fibre, filter_map, fibre]
  congr 1
  apply filter_congr
  intro u _
  change (∀ j, (σ (τ j)).val < k → u (τ j) = a (τ j)) ↔ _
  constructor
  · intro he j
    obtain ⟨j, rfl⟩ := τ.surjective j
    exact he j
  · intro he j
    exact he (τ j)

theorem conditional_reorder (s : Finset (Fin h → α)) (a : Fin h → α)
    (τ σ : Equiv.Perm (Fin h)) (i : Fin h) (b : α) :
    conditional (s.map (reorder τ).toEmbedding) (reorder τ a) (τ.trans σ) i b =
    conditional s a σ (τ i) b := by
  simp only [conditional, fibre_reorder, filter_map, card_map]
  rfl

/-- Symmetry in the training examples, including ties among letters.
This allows the backwards exposure of the diagonal losses at line 1999. -/
theorem predict_reorder (s : Finset (Fin h → α)) (a : Fin h → α)
    (τ : Equiv.Perm (Fin h)) (ε : ℝ) (i : Fin h) (b : α) :
    predict (s.map (reorder τ).toEmbedding) (reorder τ a) ε i b =
    predict s a ε (τ i) b := by
  unfold predict avg
  rw [← Equiv.sum_comp (reorderRank τ)
    (fun σ => conditional (s.map (reorder τ).toEmbedding) (reorder τ a) σ i b)]
  simp only [show ∀ σ, reorderRank τ σ = τ.trans σ from fun _ => rfl, conditional_reorder]

section
variable {β : Type*} [DecidableEq β]

/-- All preimages of the output tuple by a single common candidate map.
Use the restrictions to the alphabet of the words in the ball. -/
def candidates (B : Finset (α → β)) (y : Fin h → β) : Finset (Fin h → α) :=
  univ.filter fun u => ∃ g ∈ B, ∀ i, g (u i) = y i

omit [DecidableEq α] in
theorem mem_candidates {B : Finset (α → β)} {g : α → β} (hg : g ∈ B)
    (a : Fin h → α) : a ∈ candidates B (g ∘ a) :=
  mem_filter.mpr ⟨mem_univ _, g, hg, fun _ => rfl⟩

omit [DecidableEq α] in
theorem candidates_reorder (B : Finset (α → β)) (y : Fin h → β) (τ : Equiv.Perm (Fin h)) :
    candidates B (reorder τ y) = (candidates B y).map (reorder τ).toEmbedding := by
  ext u
  rw [mem_map_equiv]
  simp only [candidates, mem_filter, mem_univ, true_and]
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  constructor
  · intro hy j
    change g (u (τ.symm j)) = y j
    simpa only [reorder, Equiv.coe_fn_mk, Equiv.apply_symm_apply] using hy (τ.symm j)
  · intro hy j
    change g (u j) = y (τ j)
    simpa only [reorder, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply] using hy (τ j)

/-- The fixed-coordinate iid version at lines 3019–3028, with arbitrary
training law, including the uniform law of a chosen subset of the alphabet. -/
theorem iid_insert_loss {B : Finset (α → β)} {g : α → β} (hg : g ∈ B)
    (i : Fin h) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    {ε U : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hU : ∀ y : Fin h → β, log (candidates B y).card ≤ U) :
    (∑ a : Fin h → α, (∏ j, p (a j)) *
      -log (predict (candidates B (g ∘ a)) a ε i (a i))) ≤ U / h - log (1-ε) := by
  have hh := Nat.zero_lt_of_lt i.isLt
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  let w := fun a : Fin h → α => ∏ j, p (a j)
  let z := fun (a : Fin h → α) (j : Fin h) =>
    -log (predict (candidates B (g ∘ a)) a ε j (a j))
  have hw : ∑ a, w a = 1 := by
    unfold w
    rw [← Fintype.sum_pow, hpsum, one_pow]
  have hsame (j : Fin h) :
      (∑ a, w a * z a i) = ∑ a, w a * z a j := by
    let τ := Equiv.swap i j
    rw [← Equiv.sum_comp (reorder τ) (fun a => w a * z a i)]
    refine sum_congr rfl fun a _ => ?_
    have hw' : w (reorder τ a) = w a := Equiv.prod_comp τ (fun k => p (a k))
    rw [hw']
    have heq : g ∘ reorder τ a = reorder τ (g ∘ a) := rfl
    have hτ : τ i = j := Equiv.swap_apply_left _ _
    dsimp only [z]
    rw [heq, candidates_reorder, predict_reorder]
    change w a * -log (predict (candidates B (g ∘ a)) a ε (τ i) (a (τ i))) = _
    rw [hτ]
  calc
    _ = (∑ j, ∑ a, w a * z a j) / h := by
      simp_rw [← hsame]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hh'.ne']
    _ = ∑ a, w a * ((∑ j, z a j) / h) := by
      rw [sum_comm, sum_div]
      exact sum_congr rfl fun a _ => by rw [← mul_sum, mul_div_assoc]
    _ ≤ ∑ a, w a * (U / h - log (1-ε)) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => hp (a j))
      exact insert_loss hh (mem_candidates hg a) hε₀ hε₁ (hU _)
    _ = _ := by rw [← sum_mul, hw, one_mul]

end

section
variable [Nonempty α]

omit [Nonempty α] in
theorem predict_nonneg (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h) (b : α)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) : 0 ≤ predict s a ε i b :=
  le_trans (div_nonneg hε₀ (by positivity)) (predict_floor s a i b hε₁)

theorem predict_pos (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h) (b : α)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) : 0 < predict s a ε i b :=
  lt_of_lt_of_le (div_pos hε₀ (by exact_mod_cast Fintype.card_pos)) (predict_floor s a i b hε₁)

theorem predict_le_one (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h) (b : α)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) : predict s a ε i b ≤ 1 := by
  exact le_trans (single_le_sum (s := univ) (f := predict s a ε i)
    (fun x _ => predict_nonneg s a i x hε₀ hε₁) (mem_univ b)) (sum_predict s a ε i).le

/-- The smoothing guarantees a bounded loss even off the true tuple. -/
theorem bounded_loss (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h) (b : α)
    {n : ℝ} (hn : 1 ≤ n) (hc : (Fintype.card α : ℝ) ≤ n) :
    0 ≤ -log (predict s a (1/n) i b) ∧ -log (predict s a (1/n) i b) ≤ 2 * log n := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have hc' : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hε₀ : 0 ≤ 1 / n := by positivity
  have hε₁ : 1 / n ≤ 1 := (div_le_iff₀ hn').mpr (by simpa)
  refine ⟨neg_nonneg.mpr (log_nonpos (predict_nonneg s a i b hε₀ hε₁)
    (predict_le_one s a i b hε₀ hε₁)), ?_⟩
  have hlog := neg_le_neg (log_le_log (div_pos (div_pos zero_lt_one hn') hc')
    (predict_floor s a i b hε₁))
  rw [log_div (by positivity) hc'.ne', one_div, log_inv] at hlog
  rw [one_div]
  linarith only [hlog, log_le_log hc' hc]

/-- A threshold `1 / K` on a probability vector permits at most `K` answers. -/
def accepted (s : Finset (Fin h → α)) (a : Fin h → α) (ε : ℝ) (i : Fin h) (K : ℝ) :=
  univ.filter fun b => 1 / K ≤ predict s a ε i b

theorem accepted_card (s : Finset (Fin h → α)) (a : Fin h → α) (i : Fin h)
    {ε K : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hK : 0 < K) :
    ((accepted s a ε i K).card : ℝ) ≤ K := by
  let T := accepted s a ε i K
  have h : (T.card : ℝ) * (1/K) ≤ 1 := calc
    _ = ∑ _ ∈ T, (1/K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ T, predict s a ε i b := sum_le_sum fun _ hb => (mem_filter.mp hb).2
    _ ≤ ∑ b, predict s a ε i b := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun b _ _ => predict_nonneg s a i b hε₀ hε₁)
    _ = 1 := sum_predict s a ε i
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hK, one_mul] at h
  exact h

/-- Finite success estimate for the narrow list in paper.tex 3028. -/
theorem iid_success {β : Type*} [DecidableEq β] {B : Finset (α → β)} {g : α → β}
    (hg : g ∈ B) (i : Fin h) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    {ε U K : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hU : ∀ y : Fin h → β, log (candidates B y).card ≤ U)
    (hK : 1 < K) (hrate : U / h - log (1-ε) ≤ 0.99991 * log K) :
    0.00009 ≤ ∑ a : Fin h → α,
      if a i ∈ accepted (candidates B (g ∘ a)) a ε i K then (∏ j, p (a j)) else 0 := by
  let w := fun a : Fin h → α => ∏ j, p (a j)
  let q := fun a : Fin h → α => predict (candidates B (g ∘ a)) a ε i (a i)
  let z := fun a : Fin h → α =>
    if a i ∈ accepted (candidates B (g ∘ a)) a ε i K then w a else 0
  have hw : ∑ a, w a = 1 := by
    unfold w
    rw [← Fintype.sum_pow, hpsum, one_pow]
  have hK' := zero_lt_one.trans hK
  have hbound (a : Fin h → α) : (w a - z a) * log K ≤ w a * -log (q a) := by
    have hw' : 0 ≤ w a := prod_nonneg fun _ _ => hp _
    have hq : 0 < q a := predict_pos _ _ _ _ hε₀ hε₁.le
    unfold z
    split
    · rw [sub_self, zero_mul]
      exact mul_nonneg hw' (neg_nonneg.mpr (log_nonpos hq.le
        (predict_le_one _ _ _ _ hε₀.le hε₁.le)))
    · next hfail =>
        have hf : q a ≤ 1 / K := le_of_not_ge (fun hle =>
          hfail (mem_filter.mpr ⟨mem_univ _, hle⟩))
        have hl := log_le_log hq hf
        rw [one_div, log_inv] at hl
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (by linarith only [hl]) hw'
  have hs := (sum_le_sum (s := univ) (fun a _ => hbound a)).trans
    ((iid_insert_loss hg i hp hpsum hε₀.le hε₁ hU).trans hrate)
  rw [← sum_mul, sum_sub_distrib, hw] at hs
  change 0.00009 ≤ ∑ a, z a
  linarith only [le_of_mul_le_mul_right hs (log_pos hK)]

end

section
variable {β : Type*} [DecidableEq β]

/-- Candidate maps are restrictions of ball elements to the training alphabet. -/
def restrictions (e : α ↪ β) (B : Finset (Equiv.Perm β)) : Finset (α → β) :=
  B.image fun g : Equiv.Perm β => g ∘ e

/-- Images of the output tuple under the ball that lie entirely in the alphabet. -/
def imagesIn (e : α ↪ β) (B : Finset (Equiv.Perm β)) (y : Fin h → β) :=
  (B.image fun g : Equiv.Perm β => g ∘ y).filter fun x => ∀ j, ∃ b, e b = x j

omit [DecidableEq α] in
/-- The input-list size bound is precisely the hypothesis on ball images
at lines 1948 and 1972, including when the tuple has repeated entries. -/
theorem candidates_card (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B) (y : Fin h → β) :
    (candidates (restrictions e B) y).card = (imagesIn e B y).card := by
  let emb : (Fin h → α) ↪ (Fin h → β) :=
    ⟨fun a => e ∘ a, fun _ _ heq => funext fun j => e.injective (congrFun heq j)⟩
  suffices (candidates (restrictions e B) y).map emb = imagesIn e B y by
    rw [← this, card_map]
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨f, hf, hfy⟩ := (mem_filter.mp hu).2
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    refine mem_filter.mpr ⟨mem_image.mpr ⟨g.symm, hB g hg, ?_⟩, fun j => ⟨u j, rfl⟩⟩
    funext j
    exact g.symm_apply_eq.mpr (hfy j).symm
  · intro hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
    choose u hu using he
    refine mem_map.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, g.symm ∘ e,
      mem_image.mpr ⟨g.symm, hB g hg, rfl⟩, ?_⟩, funext hu⟩
    intro j
    exact g.symm_apply_eq.mpr (hu j)

theorem ball_iid_insert_loss (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B) {g : Equiv.Perm β} (hg : g ∈ B)
    (i : Fin h) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    {ε U : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hU : ∀ y : Fin h → β, log (imagesIn e B y).card ≤ U) :
    (∑ a : Fin h → α, (∏ j, p (a j)) *
      -log (predict (candidates (restrictions e B) ((g ∘ e) ∘ a)) a ε i (a i))) ≤
    U / h - log (1-ε) := by
  have hg' : g ∘ e ∈ restrictions e B := mem_image.mpr ⟨g, hg, rfl⟩
  exact iid_insert_loss hg' i hp hpsum hε₀ hε₁ (fun y => by
    rw [candidates_card e B hB]
    exact hU y)

/-- A sufficient finite size condition for the smoothing error to fit
the slack between 0.9999 and 0.99991, as in lines 3019–3028. -/
theorem rate_bound {n K U : ℝ} (hn : 1 < n) (hK : 1 < K) (hh : 0 < h)
    (hlength : U / (0.9999 * log K) ≤ (h : ℝ))
    (hsize : 100000 / (n-1) ≤ log K) :
    U / h - log (1 - 1/n) ≤ 0.99991 * log K := by
  have hn' := zero_lt_one.trans hn
  have hn₁ := sub_pos.mpr hn
  have hlog := log_pos hK
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hU : U / h ≤ 0.9999 * log K := by
    rw [div_le_iff₀ hh', mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 0.9999 * log K)).mp hlength
  have he : 0 < 1 - 1/n := sub_pos.mpr ((div_lt_iff₀ hn').mpr (by simpa))
  have hb := log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [log_inv, show (1-1/n)⁻¹ - 1 = 1/(n-1) by field_simp; ring] at hb
  rw [show (100000 : ℝ) / (n-1) = 100000 * (1/(n-1)) by ring] at hsize
  linarith only [hb, hsize, hU]

/-- A true narrow answer is accepted with probability at least 0.00009
for the law on the selected letters, using the original full decoder. -/
theorem narrow_success [Nonempty α] (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B) {g : Equiv.Perm β} (hg : g ∈ B)
    (i : Fin h) {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hpsum : ∑ x, p x = 1)
    {n K U : ℝ} (hn : 1 < n) (hK : 1 < K) (hlength : U / (0.9999 * log K) ≤ (h : ℝ))
    (hsize : 100000 / (n-1) ≤ log K)
    (hU : ∀ y : Fin h → β, log (imagesIn e B y).card ≤ U) :
    0.00009 ≤ ∑ a : Fin h → α,
      if a i ∈ accepted (candidates (restrictions e B) ((g ∘ e) ∘ a)) a (1/n) i K
      then (∏ j, p (a j)) else 0 := by
  have hn' := zero_lt_one.trans hn
  have hg' : g ∘ e ∈ restrictions e B := mem_image.mpr ⟨g, hg, rfl⟩
  apply iid_success hg' i hp hpsum (by positivity) ((div_lt_iff₀ hn').mpr (by simpa))
    _ hK (rate_bound hn hK (Nat.zero_lt_of_lt i.isLt) hlength hsize)
  intro y
  rw [candidates_card e B hB]
  exact hU y

end

end Six.PromoInsert
end
end
