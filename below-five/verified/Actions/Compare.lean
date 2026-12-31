import Actions.Scores
import Actions.Shift
import Actions.Range

/-!
# Cost of the comparison within a stage

We use representatives themselves, with no averaging over a law on the
group. To read the next record, first remove the known representatives
on its left. All representatives to its right fix that batch pointwise.
The expense is a factor 10w in the radius for a stage of w batches.
-/
open Finset Equiv Real Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] [Fintype Ω]
    {f : G →* Perm Ω} {d : Gauge G} {P : Finset Ω} {B : ℕ → Finset Ω}
    {n b L a j : ℕ} {R : ℝ}

def u (f : G →* Perm Ω) (d : Gauge G) (P : Finset Ω) (B : ℕ → Finset Ω)
    (n b : ℕ) (R : ℝ) : ℕ → ℝ
  | 0 => (b:ℝ)*log (n:ℝ)
  | i+1 => score f (H f d (10*R) P (front B i)) (B i)

theorem prior (hn : Fintype.card Ω ≤ n) (hn' : 1 ≤ n) (hr : 0 ≤ R)
    (sizes : ∀ i < L, (B i).card ≤ b) (shifted : Shifts f d P B L R) (ha : a < L) :
    score f (J f d (4*R) P (front B a)) (B a) ≤ u f d P B n b R a := by
  have ne := jne f d P (front B a) (show 0 ≤ 4*R by positivity)
  cases a with
  | zero =>
    rw [u]
    exact (ambient ne hn).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sizes _ ha))
       (log_nonneg (by exact_mod_cast hn')))
  | succ i =>
    obtain ⟨s,hs,all⟩ := shifted i ha
    rw [u]
    unfold score
    apply log_le_log (by exact_mod_cast positive f (B (i+1)) ne)
    rw [next]
    exact Nat.cast_le.mpr (shift hs all)

def factor (w : ℕ) : ℝ := w*10

theorem raw_upper (f : G →* Perm Ω) (d : Gauge G) (P : Finset Ω)
    (B : ℕ → Finset Ω) (a j : ℕ) (hr : 0 ≤ R) :
    score f (J f d (2*R) P (front B a)) (span B a (j+1)) ≤
      score f (J f d (2*R) P (front B a)) (span B a j) +
      score f (J f d (4*R) P (front B (a+j))) (B (a+j)) := by
  rw [span]
  apply add_upper (jne _ _ _ _ (by positivity)) (jne _ _ _ _ (by positivity))
  intro x hx y hy fix
  rw [show 4*R = 2*(2*R) by ring]
  exact jdiff (combine B a j) hx hy fix

theorem raw_lower (f : G →* Perm Ω) (d : Gauge G) (P : Finset Ω)
    (B : ℕ → Finset Ω) (a j : ℕ) (hr : 0 ≤ R) :
    score f (H f d (factor j*R) P (front B a)) (span B a j) +
      score f (H f d (10*R) P (front B (a+j))) (B (a+j)) ≤
        score f (H f d (factor (j+1)*R) P (front B a)) (span B a (j+1)) := by
  rw [span,show factor (j+1)*R = factor j*R + 10*R by unfold factor; push_cast; ring]
  apply add_lower (hne _ _ _ _ (by unfold factor; positivity)) (hne _ _ _ _ (by positivity))
  · intro x hx y hy
    rw [← combine] at hy
    exact hprod hx ⟨hy.1,hy.2.1,hy.2.2.sub subset_union_left⟩
  · intro y hy
    rw [← combine] at hy
    exact hy.2.2.sub subset_union_right

theorem compare (hn : Fintype.card Ω ≤ n) (hn' : 1 ≤ n) (hr : 0 ≤ R)
    (sizes : ∀ i < L, (B i).card ≤ b) (shifted : Shifts f d P B L R) (le : a+j ≤ L) :
    score f (J f d (2*R) P (front B a)) (span B a j) + u f d P B n b R (a+j) ≤
      score f (H f d (factor j*R) P (front B a)) (span B a j) + u f d P B n b R a := by
  induction j with
  | zero =>
    rw [span,add_zero,empty _ (jne _ _ _ _ (by positivity))]
    exact add_le_add (nonneg _ _ _) le_rfl
  | succ j ih =>
    have low := raw_lower f d P B a j hr
    have high := raw_upper f d P B a j hr
    have one := prior hn hn' hr sizes shifted (a:=a+j) (by omega)
    have pre := ih (by omega)
    rw [← Nat.add_assoc,u]
    linarith only [low,high,one,pre]

#print axioms compare
end JoinActions
end
