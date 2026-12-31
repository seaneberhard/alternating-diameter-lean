import Ten.TupleTrace

/-!
# Extending the tuple length before taking the next power

The hypothesis on fixed letters is required only on quotients with nonzero
weight whose square is nonidentity. At tuple length t+j the part which
can be concentrated in an elementary coset is charged separately. This is
the use of the involution lemma in Section 8.
-/
open Finset
open scoped Classical
noncomputable section

namespace Ten.Involution
variable {n : ℕ}

theorem extra (m t j : ℕ) {B : ℝ} (bound : (m:ℝ) ≤ B) :
    (m.descFactorial (t+j) : ℝ) ≤ B^j * (m.descFactorial t:ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, Nat.cast_mul, pow_succ', mul_assoc]
    have h : ((m - (t+j):ℕ):ℝ) ≤ B := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans bound
    exact mul_le_mul h ih (by positivity) ((Nat.cast_nonneg _).trans bound)

variable (H : Subgroup (Equiv.Perm (Fin n))) (w : H → ℝ)

def moment (t : ℕ) : ℝ :=
  ∑ u, w u * ∑ v, w v * ((fixedCount (Fin n) (u⁻¹*v)).descFactorial t)

def noHit (B : ℝ) : Prop := ∀ u v : H, w u ≠ 0 → w v ≠ 0 → (u⁻¹*v)^2 ≠ 1 →
  (fixedCount (Fin n) (u⁻¹*v):ℝ) ≤ B

variable (hw : ∀ u, 0 ≤ w u) {B : ℝ} (hB : 0 ≤ B) (test : noHit H w B)

include hw hB test in
theorem new_terms (t j : ℕ) :
    (∑ u, w u * ∑ v, keep u v (w v) *
      ((fixedCount (Fin n) (u⁻¹*v)).descFactorial (t+j))) ≤ B^j * moment H w t := by
  unfold moment
  rw [mul_sum]
  apply sum_le_sum
  intro u _
  by_cases hu : w u = 0
  · simp [hu]
  rw [mul_left_comm (B^j)]
  apply mul_le_mul_of_nonneg_left _ (hw u)
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm (B^j)]
  by_cases hv : w v = 0
  · simp [hv,keep]
  unfold keep
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (extra _ t j (test u v hu hv h)) (hw v)
  · rw [zero_mul]
    exact mul_nonneg (hw v) (by positivity)

include hw hB test in
theorem extend (hn : 0 < n) (total : ∑ u, w u = 1)
    {A : ℝ} (ha : 0 ≤ A) (cap : cosetBound w A)
    {t : ℕ} (mix : moment H w t ≤ 3) (j : ℕ) :
    moment H w (t+j) ≤
      2 * n.descFactorial (t+j) * A + 12 * ((n:ℝ)^2 + 1) * B^j := by
  have price := (new_terms H w hw hB test t j).trans
    (mul_le_mul_of_nonneg_left mix (pow_nonneg hB j))
  refine (estimate H hn (t+j) w hw total ha cap).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left price (by positivity : 0 ≤ 4*((n:ℝ)^2+1))).trans ?_
  exact le_of_eq (by ring)

end Ten.Involution
end
#print axioms Ten.Involution.extend
