import Reduction.ReadPlainHolder

/-! Signed incidence sums by harmonic cancellation and the direct
Hölder bound for variables appearing in at least two factors. -/
noncomputable section
open Finset Classical
namespace Babai.Alt.Reading.Plain
open Deletion
variable {n q : ℕ} {u : Tuples n q → ℝ}
  {I J : Type} [Fintype I] [Fintype J]

/-- Eliminate a variable appearing in just one factor. Each surviving
term identifies it with a different variable and retains the cover. -/
theorem signed (a : J → Fin q → I) (hu : Harmonic u) (norm : energy u ≤ 1)
    (h : Incidence.covers a) :
    |∑ x : I ↪ Fin n, Incidence.form a u x| ≤ ((Fintype.card I).factorial : ℝ) := by
  generalize hd : Fintype.card I = d
  induction d generalizing I with
  | zero =>
    have no := Fintype.card_eq_zero_iff.mp hd
    simpa only [Nat.factorial_zero, Nat.cast_one] using
      Plain.regular a (fun i => isEmptyElim i) norm
  | succ d ih =>
    by_cases good : ∀ i, 2 ≤ ∑ j, bit (i ∈ Incidence.letters a j)
    · exact (Plain.regular a good norm).trans (Nat.one_le_cast.mpr (Nat.factorial_pos _))
    obtain ⟨i, j, hit, uniq⟩ := Incidence.singleton a h good
    have sz : Fintype.card (Rest i) = d := by
      unfold Rest
      rw [Fintype.card_subtype_compl (fun x => x = i), hd]
      simp
    rw [Deletion.remove i (Incidence.form a u) (Incidence.cancel a i hu hit uniq), abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have part (r : Rest i) (_ : r ∈ univ) :
        |∑ x : Rest i ↪ Fin n, Incidence.form a u (x ∘ put i id r)| ≤ (d.factorial : ℝ) :=
      ih (fun j => put i id r ∘ a j) (Incidence.collapse a i h r) sz
    refine (sum_le_sum part).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ, sz, Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

#print axioms Babai.Alt.Reading.Plain.signed

end Babai.Alt.Reading.Plain
end
