import Actions.Scales

/-!
# The accumulated cost inside one block

Starting the first stage costs b log n. Each further loss is an
endpoint of one of the two sums which have moved by a single step.
-/
open Finset Equiv Real Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] [Fintype Ω]
    {f : G →* Perm Ω} {d : Gauge G} {P : Finset Ω} {B : ℕ → Finset Ω}
    {n b L a w N : ℕ} {R : ℝ}

def ceiling (N : ℕ) := (N:ℝ)*log (N:ℝ)
def fee (n b w N : ℕ) := ceiling N + ((w:ℝ)*b)*log (n:ℝ)

theorem c_limit (f : G →* Perm Ω) (d : Gauge G) (A : Finset Ω) (hr : 0 ≤ R)
    (hn : 1 ≤ N) (room : P.card ≤ N) :
    C f d P A R ≤ ceiling N :=
  limited (jne _ _ _ _ hr) hn room (fun _ h => h.2.1)

theorem v_limit (f : G →* Perm Ω) (d : Gauge G) (P A T : Finset Ω) (hr : 0 ≤ R)
    (hn : Fintype.card Ω ≤ n) (hn' : 1 ≤ n) (room : T.card ≤ w*b) :
    V f d P A T R ≤ ((w:ℝ)*b)*log (n:ℝ) := by
  have l : (T.card:ℝ) ≤ (w:ℝ)*b := by exact_mod_cast room
  exact (ambient (hne _ _ _ _ hr) hn).trans (mul_le_mul_of_nonneg_right l
    (log_nonneg (by exact_mod_cast hn')))

def U (f : G →* Perm Ω) (d : Gauge G) (P : Finset Ω)
    (B : ℕ → Finset Ω) (n b i : ℕ) (r : ℝ) := u f d P B n b r i

theorem oneStage (hn : Fintype.card Ω ≤ n) (hn' : 1 ≤ n) (hr : 0 ≤ R) (hw : 1 ≤ w)
    (hnn : 1 ≤ N) (room : P.card ≤ N) (D : ℕ)
    (sizes : ∀ i < L, (B i).card ≤ b) (shifted : Shifts f d P B L R) (le : a+w ≤ L) :
    total w D R (C f d P (front B a)) + total w D R (U f d P B n b (a+w)) ≤
      total w D R (C f d P (front B (a+w))) + total w D R (U f d P B n b a) + fee n b w N := by
  have last := hr.trans (first hw hr D)
  exact transport hw hr D _ _ (V f d P (front B a) (span B a w)) _ _
    (fun r h => stage hn hn' (hr.trans h) hw sizes (shifts_up _ shifted h) le)
    (nonneg _ _ _) (nonneg _ _ _) (c_limit _ _ _ last hnn room)
    (v_limit _ _ _ _ _ last hn hn' (span_card B sizes le))

theorem stages (hn : Fintype.card Ω ≤ n) (hn' : 1 ≤ n) (hr : 0 ≤ R) (hw : 1 ≤ w)
    (hnn : 1 ≤ N) (room : P.card ≤ N) (D : ℕ)
    (sizes : ∀ i < L, (B i).card ≤ b) (shifted : Shifts f d P B L R)
    (j : ℕ) (le : j*w ≤ L) :
    total w D R (C f d P ∅) + total w D R (U f d P B n b (j*w)) ≤
      total w D R (C f d P (front B (j*w))) + D*((b:ℝ)*log (n:ℝ)) +
      j*fee n b w N := by
  induction j with
  | zero =>
    rw [zero_mul,Nat.cast_zero,zero_mul,add_zero,← total_const w D R]
    exact le_rfl
  | succ j ih =>
    rw [Nat.succ_mul] at le ⊢
    have a := ih (by omega)
    have c := oneStage hn hn' hr hw hnn room D sizes shifted le
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith only [a,c]

theorem through (hn : Fintype.card Ω ≤ n) (hn' : 1 ≤ n) (hr : 0 ≤ R) (hw : 1 ≤ w)
    (hnn : 1 ≤ N) (room : P.card ≤ N) (D r : ℕ)
    (sizes : ∀ i < r*w, (B i).card ≤ b) (shifted : Shifts f d P B (r*w) R) :
    total w D R (C f d P ∅) ≤
      total w D R (C f d P (front B (r*w))) + D*((b:ℝ)*log (n:ℝ)) +
      r*fee n b w N := by
  have pos : 0 ≤ total w D R (U f d P B n b (r*w)) := by
    apply total_nonneg hw hr
    intro x _
    unfold U
    cases r*w with
    | zero =>
      rw [u]
      exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hn'))
    | succ j =>
      rw [u]
      exact nonneg _ _ _
  exact (le_add_of_nonneg_right pos).trans (stages hn hn' hr hw hnn room D sizes shifted r le_rfl)

#print axioms through
end JoinActions
end
