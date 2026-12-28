import Mathlib.Algebra.Order.Star.Real
import Six.BlockNext
import Mathlib.Analysis.Matrix.PosDef

/-! The nonlinear trace comparison for paper.tex 2799–2803. Since all four
exponents d are powers of two, iterating a diagonal square inequality in
one eigenbasis suffices. -/

namespace Six.BlockNext
open Matrix Unitary
open scoped Matrix
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {K L : Matrix X X ℝ}

theorem diagonal_square_le (h : L.IsHermitian) (i : X) :
    L i i ^ 2 ≤ (L ^ 2) i i := by
  rw [pow_two, pow_two, Matrix.mul_apply]
  apply Finset.single_le_sum (f := fun j => L i j * L j i) _ (Finset.mem_univ i)
  intro j _
  have hs : L j i = L i j := by simpa using h.apply i j
  rw [hs]
  exact mul_self_nonneg _

theorem diagonal_pow_le (h : L.PosSemidef) (i : X) (m : ℕ) :
    L i i ^ (2 ^ m) ≤ (L ^ (2 ^ m)) i i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg h.diag_nonneg _) ih 2).trans
      (diagonal_square_le (h.isHermitian.pow _) i)

theorem trace_pow_two_mono (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (L - K).PosSemidef) (m : ℕ) :
    (K ^ (2 ^ m)).trace ≤ (L ^ (2 ^ m)).trace := by
  let U := hK.1.eigenvectorUnitary
  let f := conjStarAlgAut ℝ (Matrix X X ℝ) (star U)
  have hf (A : Matrix X X ℝ) : f A = (U : Matrix X X ℝ)ᴴ * A * U := by
    exact conjStarAlgAut_star_apply U A
  have ht (A : Matrix X X ℝ) : (f A).trace = A.trace := by
    rw [hf, trace_mul_cycle, show (U : Matrix X X ℝ) * (U : Matrix X X ℝ)ᴴ = 1 from
      coe_mul_star_self U, one_mul]
  have hpos (A : Matrix X X ℝ) (hA : A.PosSemidef) : (f A).PosSemidef := by
    rw [hf]
    exact hA.conjTranspose_mul_mul_same _
  have hd : f K = diagonal hK.1.eigenvalues := by
    simpa [f, U, Function.comp_def] using hK.1.conjStarAlgAut_star_eigenvectorUnitary
  have hle (i : X) : hK.1.eigenvalues i ≤ f L i i := by
    have hsub := hpos _ hKL
    rw [map_sub, hd] at hsub
    simpa only [Matrix.sub_apply, diagonal_apply_eq, sub_nonneg] using hsub.diag_nonneg (i := i)
  rw [← ht (K ^ (2 ^ m)), ← ht (L ^ (2 ^ m)), map_pow, map_pow, hd, diagonal_pow,
    trace_diagonal, Matrix.trace]
  apply Finset.sum_le_sum
  intro i _
  exact (pow_le_pow_left₀ (hK.eigenvalues_nonneg i) (hle i) _).trans
    (diagonal_pow_le (hpos _ hL) i m)

/-- The exponent of every tested block is dyadic. -/
def depth : Fin 4 → ℕ := ![7, 5, 3, 2]
theorem d_eq_two_pow (i : Fin 4) : d i = 2 ^ depth i := by fin_cases i <;> decide

theorem trace_power_mono (hK : K.PosSemidef) (hL : L.PosSemidef)
    (hKL : (L - K).PosSemidef) (i : Fin 4) :
    (K ^ d i).trace ≤ (L ^ d i).trace := by
  rw [d_eq_two_pow]
  exact trace_pow_two_mono hK hL hKL _

/-- Noncommuting matrix comparison before conditioning. U is a contraction
and A is the preceding positive walk on tuple space. -/
theorem trace_before_conditioning {i j : Fin 4} (hij : i ≤ j) {A U : Matrix X X ℝ}
    (ha : A.IsHermitian) (hu : (1 - Uᴴ * U).PosSemidef) :
    let Z := U * A ^ copies i j
    ((Zᴴ * Z) ^ d j).trace ≤ (A ^ M i).trace := by
  let P := A ^ copies i j
  have hP : Pᴴ = P := (ha.pow _).eq
  have hp : ((Pᴴ * P) ^ d j) = A ^ M i := by
    rw [hP, ← pow_two, ← pow_mul, show P = A ^ copies i j by rfl, ← pow_mul, copies_exact hij]
  dsimp only
  rw [← hp]
  refine trace_power_mono (posSemidef_conjTranspose_mul_self _)
    (posSemidef_conjTranspose_mul_self _) ?_ j
  have hh := hu.conjTranspose_mul_mul_same P
  rw [mul_sub, sub_mul, mul_one] at hh
  simpa only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hh

end

end Six.BlockNext
