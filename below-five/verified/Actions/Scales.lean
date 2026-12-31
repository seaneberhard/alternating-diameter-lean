import Actions.Stage

/-!
# A sum over discrete radii

At every stage we use the same geometric scale of radii. Shifting the
scale costs at most one endpoint value. This small extra charge on the
old actions lets the boundary terms of adjacent stages cancel exactly.
-/
open Finset Real
noncomputable section
namespace JoinActions

def radius (w : ℕ) (R : ℝ) (i : ℕ) := factor w ^ i * R

def total (w D : ℕ) (R : ℝ) (f : ℝ → ℝ) := ∑ i ∈ range D, f (radius w R i)
variable {w D : ℕ} {R M : ℝ}

theorem rising (hw : 1 ≤ w) (hr : 0 ≤ R) {i j : ℕ} (le : i ≤ j) :
    radius w R i ≤ radius w R j :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [factor_low hw]) le) hr

theorem first (hw : 1 ≤ w) (hr : 0 ≤ R) (i : ℕ) : R ≤ radius w R i := by
  simpa [radius] using rising hw hr (Nat.zero_le i)

theorem shift_radius (w i : ℕ) (R : ℝ) :
    factor w * radius w R i = radius w R (i+1) := by
  rw [radius,radius,pow_succ',mul_assoc]

theorem total_const (w D : ℕ) (R c : ℝ) : total w D R (fun _ => c) = D*c := by
  simp [total]

theorem total_mono (hw : 1 ≤ w) (hr : 0 ≤ R) (D : ℕ) {f g : ℝ → ℝ}
    (le : ∀ r, R ≤ r → f r ≤ g r) : total w D R f ≤ total w D R g :=
  sum_le_sum fun i _ => le _ (first hw hr i)

theorem total_nonneg (hw : 1 ≤ w) (hr : 0 ≤ R) (D : ℕ) {f : ℝ → ℝ}
    (pos : ∀ r, R ≤ r → 0 ≤ f r) : 0 ≤ total w D R f :=
  sum_nonneg fun i _ => pos _ (first hw hr i)

theorem offset (w D : ℕ) (R : ℝ) (f : ℝ → ℝ) :
    total w D R (fun r => f (factor w*r)) + f R =
      total w D R f + f (radius w R D) := by
  induction D with
  | zero => simp [total,radius]
  | succ i ih =>
    unfold total at *
    rw [sum_range_succ,sum_range_succ,← shift_radius]
    linarith only [ih]

theorem shift_cost (w D : ℕ) (R : ℝ) (f : ℝ → ℝ) (low : 0 ≤ f R)
    (cap : f (radius w R D) ≤ M) :
    total w D R (fun r => f (factor w*r)) ≤ total w D R f + M := by
  linarith only [offset w D R f,low,cap]

theorem last_bound (hw : 1 ≤ w) (hr : 0 ≤ R) (D : ℕ) {f : ℝ → ℝ}
    (inc : ∀ r s, R ≤ r → r ≤ s → f r ≤ f s) :
    total w D R f ≤ D*f (radius w R D) := by
  rw [← total_const w D R]
  exact sum_le_sum fun i hi => inc _ _ (first hw hr i)
    (rising hw hr (mem_range.mp hi).le)

theorem transport (hw : 1 ≤ w) (hr : 0 ≤ R) (D : ℕ) (c c' v u u' : ℝ → ℝ)
    {m n : ℝ} (cmp : ∀ r, R ≤ r → c r + v r + u' r ≤
      c' (factor w*r) + v (factor w*r) + u r)
    (lc : 0 ≤ c' R) (lv : 0 ≤ v R)
    (mc : c' (radius w R D) ≤ m) (mv : v (radius w R D) ≤ n) :
    total w D R c + total w D R u' ≤ total w D R c' + total w D R u + (m+n) := by
  have a := total_mono hw hr D (f:=fun r => c r + v r + u' r)
    (g:=fun r => c' (factor w*r) + v (factor w*r) + u r) cmp
  have b := shift_cost w D R c' lc mc
  have e := shift_cost w D R v lv mv
  unfold total at *
  simp only [sum_add_distrib] at a
  linarith only [a,b,e]

#print axioms transport
end JoinActions
end
