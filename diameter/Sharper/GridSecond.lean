import OpenCore
import GridPair

/-!
## A second moment bound for a Cartesian grid

For the repeated-grid test take Y = dif X i j (without the extra factor n).
The line sums and maximum are then at most 4 times the line energy bound
and 4 times the maximum squared entry, respectively. Scale the resulting
second moment by n² for the test in the proof of the quarter proposition.

We average the covariance over ordered index pairs. Every coincident
coordinate can pay the off-diagonal bound. The full diagonal is paid at
its exact probability, independently of that upper bound.
-/
noncomputable section

open Finset
open Diameter250.Faster.Independent.Core
namespace Diameter250.Faster.Independent.GridSecond

variable {P : Type} [Fintype P] {l n : ℕ} [NeZero l] [NeZero n]

theorem second_expansion {Ω I : Type*} (μ : Law Ω) (ν : Law I)
    (V : Ω → I → ℝ) (m : ℝ) :
    μ.ex (fun z => (ν.ex (V z) - m)^2) =
      ν.ex (fun i => ν.ex (fun j => μ.ex (fun z => (V z i - m) * (V z j - m)))) := by
  have h (z : Ω) : (ν.ex (V z) - m)^2 =
      ν.ex (fun i => ν.ex (fun j => (V z i - m) * (V z j - m))) := by
    simp only [Law.ex_const_mul, Law.ex_mul_const, Law.ex_sub, Law.ex_const, sq]
  rw [μ.ex_congr h, μ.ex_comm ν]
  exact ν.ex_congr fun i => μ.ex_comm ν (fun z j => (V z i - m) * (V z j - m))

theorem one_coordinate (c : P) (a : Fin l) (B : ℝ) :
    (unif (Index P l)).ex (fun j => if j c = a then B else 0) = B / (l : ℝ) := by
  have h : (unif (Index P l)).map (fun j => j c) = unif (Fin l) := by
    rw [unif_pi (fun _ : P => Fin l), Law.pi_map_apply]
  rw [← Law.ex_map (unif (Index P l)) (fun j => j c)
    (fun b => if b = a then B else 0), h, ex_unif]
  simp

variable [DecidableEq P]

theorem full_diagonal (i : Index P l) (C : ℝ) :
    (unif (Index P l)).ex (fun j => if j = i then C else 0) =
      C / (l : ℝ)^Fintype.card P := by
  rw [ex_unif]
  simp [Index]

/-- Count the contributions for one fixed first index. -/
theorem count_pairs (i : Index P l) (F : Index P l → ℝ) {B C : ℝ} (hB : 0 ≤ B)
    (hd : ∀ j, (∀ c, i c ≠ j c) → F j = 0)
    (hn : ∀ j, i ≠ j → F j ≤ B)
    (he : F i ≤ C) :
    (unif (Index P l)).ex F ≤
      (Fintype.card P : ℝ) * B / l + C / (l : ℝ)^Fintype.card P := by
  let w (c : P) (j : Index P l) : ℝ := if j c = i c then B else 0
  have hw (c : P) (j : Index P l) : 0 ≤ w c j := by
    unfold w
    split
    · exact hB
    · exact le_rfl
  have hsum (j : Index P l) : 0 ≤ ∑ c, w c j :=
    sum_nonneg fun c _ => hw c j
  have hu (j : Index P l) : F j ≤ (∑ c, w c j) + if j = i then C else 0 := by
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl]
      exact he.trans (le_add_of_nonneg_left (hsum i))
    rw [ite_eq_right h, add_zero]
    by_cases d : ∀ c, i c ≠ j c
    · exact (hd j d).le.trans (hsum j)
    push Not at d
    obtain ⟨c,hc⟩ := d
    have t : w c j ≤ ∑ a, w a j := single_le_sum (fun a _ => hw a j) (mem_univ c)
    rw [show w c j = B from ite_eq_left hc.symm] at t
    exact (hn j (Ne.symm h)).trans t
  refine ((unif (Index P l)).ex_mono hu).trans_eq ?_
  rw [Law.ex_add, Law.ex_sum _ univ w, full_diagonal]
  simp only [w, one_coordinate, sum_const, card_univ, nsmul_eq_mul, mul_div_assoc]

/-- Assembly from individual covariance estimates. -/
theorem grid_second_of_pairs (Y : Input P n → ℝ) {B C : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i j : Index P l, (∀ c, i c ≠ j c) →
      (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
        (Y (pick z j) - (unif (Input P n)).ex Y)) = 0)
    (hn : ∀ i j : Index P l, i ≠ j →
      (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
        (Y (pick z j) - (unif (Input P n)).ex Y)) ≤ B)
    (he : ∀ i : Index P l,
      (unif (Grid P n l)).ex (fun z => (Y (pick z i) - (unif (Input P n)).ex Y) *
        (Y (pick z i) - (unif (Input P n)).ex Y)) ≤ C) :
    (unif (Grid P n l)).ex (fun z => (avg Y z - (unif (Input P n)).ex Y)^2) ≤
      (Fintype.card P : ℝ) * B / l + C / (l : ℝ)^Fintype.card P := by
  unfold avg
  rw [second_expansion (unif (Grid P n l)) (unif (Index P l))
    (fun z i => Y (pick z i)) ((unif (Input P n)).ex Y)]
  apply Law.ex_le_const
  intro i
  exact count_pairs i _ hB (hd i) (hn i) (he i)

variable [Nonempty P]

/-- One independent grid. The line bound A is a sum over n letters. -/
theorem grid_second (Y : Input P n → ℝ) {A D : ℝ}
    (h0 : ∀ z, 0 ≤ Y z) (hD : ∀ z, Y z ≤ D)
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A) :
    (unif (Grid P n l)).ex (fun z => (avg Y z - (unif (Input P n)).ex Y)^2) ≤
      (Fintype.card P : ℝ) * (A / n)^2 / l + D * (A / n) / (l : ℝ)^Fintype.card P :=
  grid_second_of_pairs (l := l) (C := D * (A / n)) Y (sq_nonneg (A / (n : ℝ)))
    (GridPair.center_disjoint Y)
    (fun i j => GridPair.center_ne Y i j h0 hline)
    (fun i => GridPair.center_diag Y i i h0 hD hline rfl)

/-- A refinement retaining the true mean. For a family of rare tests the
sum of these error bounds depends on their total mass. -/
theorem grid_second_mean (Y : Input P n → ℝ) {A D : ℝ}
    (h0 : ∀ z, 0 ≤ Y z) (hD : ∀ z, Y z ≤ D)
    (hline : ∀ (z : Input P n) (c : P), ∑ a, Y (Function.update z c a) ≤ A) :
    let m := (unif (Input P n)).ex Y
    (unif (Grid P n l)).ex (fun z => (avg Y z - m)^2) ≤
      (Fintype.card P : ℝ) * (A / n * m - m^2) / l + (D * m - m^2) / (l : ℝ)^Fintype.card P := by
  intro m
  have hB : 0 ≤ A / n * m - m^2 := by
    rw [sq]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (GridPair.mean_le Y hline)
      ((unif (Input P n)).ex_nonneg Y h0))
  refine grid_second_of_pairs (l := l) (C := D * m - m^2) Y hB
    (GridPair.center_disjoint Y) ?_ ?_
  · intro i j hij
    rw [GridPair.centered_identity]
    exact sub_le_sub (GridPair.pair_ne_sharp Y i j h0 hline hij) le_rfl
  · intro i
    rw [GridPair.centered_identity]
    exact sub_le_sub (GridPair.pair_diag_sharp Y i i h0 hD rfl) le_rfl

end Diameter250.Faster.Independent.GridSecond
