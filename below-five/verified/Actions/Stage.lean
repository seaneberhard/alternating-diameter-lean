import Actions.Compare

/-!
# Retaining earlier actions while an extra batch is fixed
-/
open Finset Equiv Real Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] [Fintype Ω]
    {f : G →* Perm Ω} {d : Gauge G} {P : Finset Ω} {B : ℕ → Finset Ω}
    {n b L a w : ℕ} {R : ℝ}

def C (f : G →* Perm Ω) (d : Gauge G) (P A : Finset Ω) (R : ℝ) :=
  score f (J f d R P A) P

def V (f : G →* Perm Ω) (d : Gauge G) (P A T : Finset Ω) (R : ℝ) :=
  score f (H f d R P A) T

theorem factor_low (hw : 1 ≤ w) : 10 ≤ factor w := by
  unfold factor
  have h : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  linarith

theorem combine_actions (f : G →* Perm Ω) (d : Gauge G) (P A T : Finset Ω) (hr : 0 ≤ R) :
    C f d P A R + V f d P A T R ≤
      score f (J f d (2*R) P A) T + C f d P (A ∪ T) (4*R) := by
  have l : C f d P A R + V f d P A T R ≤ score f (J f d (2*R) P A) (P ∪ T) := by
    rw [two_mul]
    exact add_lower (jne _ _ _ _ hr) (hne _ _ _ _ hr)
      (fun _ hx _ hy => jprod hx (hj hy)) (fun _ hy => hy.2.1) T
  rw [union_comm] at l
  refine l.trans (add_upper (jne _ _ _ _ (by positivity)) (jne _ _ _ _ (by positivity)) ?_ P)
  intro x hx y hy fix
  rw [show 4*R = 2*(2*R) by ring]
  exact jdiff rfl hx hy fix

theorem stage (hn : Fintype.card Ω ≤ n) (hn' : 1 ≤ n) (hr : 0 ≤ R) (hw : 1 ≤ w)
    (sizes : ∀ i < L, (B i).card ≤ b) (shifted : Shifts f d P B L R) (le : a+w ≤ L) :
    C f d P (front B a) R + V f d P (front B a) (span B a w) R +
      u f d P B n b R (a+w) ≤ C f d P (front B (a+w)) (factor w*R) +
      V f d P (front B a) (span B a w) (factor w*R) + u f d P B n b R a := by
  have t := combine_actions f d P (front B a) (span B a w) hr
  rw [combine] at t
  have q := compare hn hn' hr sizes shifted le
  have m : C f d P (front B (a+w)) (4*R) ≤ C f d P (front B (a+w)) (factor w*R) :=
    score_mono _ _ (jne _ _ _ _ (by positivity))
      (jsub (mul_le_mul_of_nonneg_right (by linarith only [factor_low hw]) hr))
  unfold V at *
  linarith only [t,q,m]

#print axioms stage
end JoinActions
end
