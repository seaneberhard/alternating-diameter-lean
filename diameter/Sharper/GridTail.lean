import GridSecond
import GridConfidence
import OpenCore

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
