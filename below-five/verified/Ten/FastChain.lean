import Ten.TraceWindow
import Ten.TraceDecay

/-!
# Iterating accelerated steps on a fixed law

The long-tuple input is only needed when the current trace is at
most three. In applications this is where the fixed-point and
involution tests enter.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Climb
open Ten.Twist

variable {I X : Type*} [Fintype I] [Fintype X] (w : I → ℝ) (g : I → Perm X)

theorem fast_climb (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1)
    (pos : ∀ t, (matrix (Fin t) w g).PosSemidef)
    {m k : ℕ} (hm : 0 < m) (many : 3*m ≤ k)
    (t : ℕ → ℕ) (M : ℕ → ℝ)
    (bound : ∀ i < k, 1 ≤ M i)
    (cert : ∀ i < k, Window (Fintype.card X) (m+i) (t i) (t (i+1)) (M i))
    (initial : traceAt w g (t 0) m ≤ 3)
    (extra : ∀ i (hi : i < k), traceAt w g (t i) (m+i) ≤ 3 →
       traceAt w g (t i + (cert i hi).j) (m+i) ≤ M i ^ (cert i hi).j) :
    traceAt w g (t k) (m+k) ≤ 2 := by
  let a := fun i => traceAt w g (t i) (m+i) - 1
  have h : a 0 ≤ 2 := by dsimp [a];linarith
  have step (i : ℕ) (hi : i < k) (ha : a i ≤ 2) :
      a (i+1) ≤ max 1 ((1-1/(2*((m+i:ℕ):ℝ)))*a i) := by
    have ho : traceAt w g (t i) (m+i) ≤ 3 := by dsimp [a] at ha;linarith
    change traceAt w g (t (i+1)) (m+(i+1)) - 1 ≤ _
    rw [← Nat.add_assoc m i 1]
    exact run_window w g hw norm pos (by omega) (bound i hi) (cert i hi) ho (extra i hi ho)
  have e := terminal_decay hm many a h step
  dsimp only [a] at e
  linarith

end Ten.Climb

#print axioms Ten.Climb.fast_climb
