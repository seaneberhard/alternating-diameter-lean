import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
All thirteen rows of the training table, short-conjugates.tex lines 3102–3126
and 3148–3151. Entries are scaled by 1000, 1000, 100, 10000, 100, 1 respectively.
The final two fields give the rational value of the sampling rate a.
-/

namespace Six.CostTrainRow

noncomputable def z (c p : ℝ) : ℝ := 0.1935 * (1+p-c)
noncomputable def y (c p : ℝ) : ℝ := 1+p-c+z c p
noncomputable def m (out : ℝ) : ℕ := 2 * ⌊0.999^2 * out^2 / 4.84⌋₊ - 2
noncomputable def gamma (c out : ℝ) : ℝ := (2.21*c - 1.999) / m out
noncomputable def alpha (c p out : ℝ) : ℝ :=
  (0.4754 * z c p - 2 * gamma c out - 0.00002) / (2*p) - 0.0000025
noncomputable def a (c p out : ℝ) : ℝ := 0.9999 * alpha c p out

theorem sqrt_slack : 1 + Real.sqrt 2 < (2.42 : ℝ) := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Uniform bound on the longest test list from lines 3037–3040. -/
private theorem list_bound {N : ℕ} (h : N ≤ 12) :
    14 * 4.86 * (1.434 : ℝ) ^ (N + 205) < 10 ^ 120 := by
  have hpow : (1.434 : ℝ) ^ (N + 205) ≤ 2 ^ 217 :=
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.434)
      (by norm_num : (1.434:ℝ) ≤ 2) _).trans (pow_le_pow_right₀ (by norm_num)
        (show N + 205 ≤ 217 from Nat.add_le_add_right h 205))
  exact (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 14 * 4.86)).trans_lt
    (by norm_num)

structure Valid (b c s p out : ℝ) (N : ℕ) : Prop where
  two_p_le : 2 * p ≤ b
  b_le_c : b ≤ c
  c_sub_p : c - p < 0.69
  p_low : 0.5 ≤ p
  s_pos : 0 < s
  out_pos : 0 < out
  B_pos : 0 < b - 0.00001
  N_low : 10 ≤ N
  N_high : N ≤ 12
  list_lower : s ≤ 4.86 * 1.434 ^ N - 2.445
  list_upper : 14 * 4.86 * (1.434 : ℝ) ^ (N + 205) < 10 ^ 120
  z_low : 0.06 < z c p
  z_high : z c p < 0.0975
  first_margin : 0.001 < 0.4837 * (y c p - 4*z c p) + 0.9837*z c p - 2*z c p
  second_margin : 0.001 < 0.4837 * (y c p - 2*z c p) - 2*z c p
  third_margin : 0.001 < 0.9837 * y c p - 0.500001*p - 2*z c p
  z_slack : 2*z c p + 0.0004 < 0.105 + 0.9837*z c p
  m_pos : 0 < m out
  rms : 2.415 * ((m out : ℝ) + 1) < 0.999^2 * out^2
  ordinary : 2 * ((m out : ℝ) + 1) < out^2
  gamma_low : 0.0001 < gamma c out
  gamma_high : gamma c out < 0.014
  alpha_low : 0.007 < alpha c p out
  alpha_high : alpha c p out < 0.045
  a_pos : 0 < a c p out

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
  [⟨1000, 1012, 300, 5000, 4400, 12, 55057529126457, 1243750000000000⟩,
   ⟨1012, 1032, 4400, 5000, 4500, 12, 6881440557123, 162500000000000⟩,
   ⟨1032, 1065, 4500, 5000, 4600, 11, 22720862789823, 580000000000000⟩,
   ⟨1065, 1090, 4600, 5000, 5000, 10, 94812950386737, 2570000000000000⟩,
   ⟨1090, 1120, 5000, 5000, 6400, 10, 48283299630489, 1405000000000000⟩,
   ⟨1120, 1145, 6400, 5000, 6000, 10, 157652770776237, 4940000000000000⟩,
   ⟨1145, 1165, 6000, 5000, 3200, 10, 3927016902369, 140000000000000⟩,
   ⟨1165, 1185, 3200, 5825, 3900, 10, 17967517565217, 605800000000000⟩,
   ⟨1185, 1210, 3900, 5925, 4000, 10, 18095558853141, 647800000000000⟩,
   ⟨1210, 1215, 4000, 6050, 3100, 10, 1449150091407, 54175000000000⟩,
   ⟨1215, 1220, 3100, 6075, 2300, 10, 233316611561, 9720000000000⟩,
   ⟨1220, 1220, 2300, 6100, 1600, 10, 3770634768813, 207400000000000⟩,
   ⟨1220, 1220, 1600, 6100, 1145, 10, 1174773940857, 158600000000000⟩]

theorem rows_length : rows.length = 13 := by decide

theorem rows_chain : (rows.zip rows.tail).all (fun uv =>
    uv.1.c == uv.2.b && uv.1.out == uv.2.s) = true := by
  decide +kernel

def check (b c s p out N A D : ℕ) : Bool :=
  decide ((⟨b,c,s,p,out,N,A,D⟩ : Row) ∈ rows)

private def Certified (r : Row) : Prop :=
  0 < r.D ∧ Valid (r.b/1000) (r.c/1000) (r.s/100) (r.p/10000) (r.out/100) r.N ∧
    a (r.c/1000) (r.p/10000) (r.out/100) = (r.A : ℝ) / r.D




private theorem row0 : Certified ⟨1000, 1012, 300, 5000, 4400, 12, 55057529126457, 1243750000000000⟩ := by
  have hk : ⌊0.999^2 * (((4400 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 399 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row1 : Certified ⟨1012, 1032, 4400, 5000, 4500, 12, 6881440557123, 162500000000000⟩ := by
  have hk : ⌊0.999^2 * (((4500 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 417 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row2 : Certified ⟨1032, 1065, 4500, 5000, 4600, 11, 22720862789823, 580000000000000⟩ := by
  have hk : ⌊0.999^2 * (((4600 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 436 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row3 : Certified ⟨1065, 1090, 4600, 5000, 5000, 10, 94812950386737, 2570000000000000⟩ := by
  have hk : ⌊0.999^2 * (((5000 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 515 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row4 : Certified ⟨1090, 1120, 5000, 5000, 6400, 10, 48283299630489, 1405000000000000⟩ := by
  have hk : ⌊0.999^2 * (((6400 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 844 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row5 : Certified ⟨1120, 1145, 6400, 5000, 6000, 10, 157652770776237, 4940000000000000⟩ := by
  have hk : ⌊0.999^2 * (((6000 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 742 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row6 : Certified ⟨1145, 1165, 6000, 5000, 3200, 10, 3927016902369, 140000000000000⟩ := by
  have hk : ⌊0.999^2 * (((3200 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 211 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row7 : Certified ⟨1165, 1185, 3200, 5825, 3900, 10, 17967517565217, 605800000000000⟩ := by
  have hk : ⌊0.999^2 * (((3900 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 313 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row8 : Certified ⟨1185, 1210, 3900, 5925, 4000, 10, 18095558853141, 647800000000000⟩ := by
  have hk : ⌊0.999^2 * (((4000 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 329 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row9 : Certified ⟨1210, 1215, 4000, 6050, 3100, 10, 1449150091407, 54175000000000⟩ := by
  have hk : ⌊0.999^2 * (((3100 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 198 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row10 : Certified ⟨1215, 1220, 3100, 6075, 2300, 10, 233316611561, 9720000000000⟩ := by
  have hk : ⌊0.999^2 * (((2300 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 109 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row11 : Certified ⟨1220, 1220, 2300, 6100, 1600, 10, 3770634768813, 207400000000000⟩ := by
  have hk : ⌊0.999^2 * (((1600 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 52 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem row12 : Certified ⟨1220, 1220, 1600, 6100, 1145, 10, 1174773940857, 158600000000000⟩ := by
  have hk : ⌊0.999^2 * (((1145 : ℕ) : ℝ)/100)^2 / 4.84⌋₊ = 27 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  norm_num at hk
  dsimp only [Certified]
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list_bound (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [a, alpha, gamma, m, hk, z, y]
  · norm_num [a, alpha, gamma, m, hk, z]

private theorem all_rows : ∀ r ∈ rows, Certified r := by
  simp only [rows, List.forall_mem_cons, List.not_mem_nil]
  exact ⟨row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, fun _ h => h.elim⟩

theorem sound {b c s p out N A D : ℕ} (ok : check b c s p out N A D = true) :
    Valid (b/1000) (c/1000) (s/100) (p/10000) (out/100) N ∧
    a (c/1000) (p/10000) (out/100) = (A : ℝ)/D := by
  unfold check at ok
  exact (all_rows _ (of_decide_eq_true ok)).2

theorem denom_pos {b c s p out N A D : ℕ} (ok : check b c s p out N A D = true) : 0 < D := by
  unfold check at ok
  exact (all_rows _ (of_decide_eq_true ok)).1

end Six.CostTrainRow
