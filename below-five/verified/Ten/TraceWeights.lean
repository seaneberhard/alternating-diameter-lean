import Ten.HarmonicTrace

/-!
# Writing all the traces in a common range

For a probability law, the term of degree zero is one. Extend the
remaining sum to a common range using the vanishing binomials.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


variable {K X : Type*} [Fintype K] [Fintype X] (w : K → ℝ) (g : K → Perm X)

def weight (s k i : ℕ) : ℝ :=
  (s.choose (i+1):ℝ) * mass w g (Fin (i+1)) k

omit [Fintype X] in
theorem trivial_matrix (hw : ∑ a, w a = 1) :
    Twist.matrix (Fin 0) w g = 1 := by
  ext x y
  have h : x = y := Function.Embedding.ext fun i => Fin.elim0 i
  rw [h,Matrix.one_apply_eq,Twist.matrix,Matrix.of_apply]
  simpa using hw

theorem zero_mass (hw : ∑ a, w a = 1) (k : ℕ) : mass w g (Fin 0) k = 1 := by
  have e := harmonic_trace w g (I:=Fin 0) (by simp) k
  rw [trivial_matrix w g hw,one_pow,Matrix.trace_one] at e
  simpa using e.symm

theorem trace_weights (hw : ∑ a, w a = 1) {s l : ℕ} (hs : s ≤ l)
    (large : 2*l ≤ Fintype.card X) (k : ℕ) :
    ((Twist.matrix (Fin s) w g)^k).trace =
      1 + ∑ i ∈ range l, weight w g s k i := by
  have small : 2 * Fintype.card (Fin s) ≤ Fintype.card X := by
    rw [Fintype.card_fin]
    omega
  rw [harmonic_trace w g small, Fintype.card_fin, sum_range_succ',zero_mass w g hw,
    Nat.choose_zero_right,Nat.cast_one,one_mul,add_comm]
  congr 1
  change ∑ i ∈ range s, weight w g s k i = _
  apply sum_subset (range_mono hs)
  intro i _ hi
  have h : s < i+1 := by simp only [mem_range] at hi;omega
  rw [weight,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]

end Ten.Harmonic

#print axioms Ten.Harmonic.trace_weights
