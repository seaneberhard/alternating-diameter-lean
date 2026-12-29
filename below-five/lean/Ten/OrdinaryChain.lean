import Ten.Ordinary
import Ten.TraceWindow
import Ten.TraceMono
import Ten.RoundTime

/-!
# Iterating the ordinary trace estimate

A schedule consists of scalar certificates at successive tuple lengths.
There are no intermediate trace bounds in the certificate. The theorem
produces one power that works at every length up to the target.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Climb

open Ten.Twist

abbrev Step (n m t v : ℕ) := Window n m t v (2 * (n:ℝ))

variable {I X : Type*} [Fintype I] [Fintype X] (w : I → ℝ) (g : I → Perm X)
  (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1)
  (pos : ∀ t, (matrix (Fin t) w g).PosSemidef)

include hw norm pos

theorem one {m t v k : ℕ} (hm : 0 < m) (a : Step (Fintype.card X) m t v)
    (old : traceAt w g t k ≤ 2) : traceAt w g v (nextTime m k) ≤ 2 := by
  let q := blocks m k
  have p (s : ℕ) :
      (matrix (Fin s) (wordWeight w q) (wordAction g q)).PosSemidef := by
    rw [← word_power]
    exact (pos s).pow q
  have h : traceAt (wordWeight w q) (wordAction g q) t m ≤ 2 := by
    rw [trace_word]
    exact (trace_time w g hw norm (pos t) (round_up hm k)).trans old
  have e := Harmonic.ordinary _ _ (word_nonneg w hw q) (word_sum w norm q) (p t) (p (t+a.j))
    hm a.slots a.cap a.extra a.space a.start a.stop a.speed a.unit h a.growth a.cut
    a.root a.bound a.fee a.tail
  rw [trace_word] at e
  exact e

theorem chain {m k : ℕ} (hm : 0 < m) (t : ℕ → ℕ) (count : ℕ)
    (cert : ∀ i < count, Step (Fintype.card X) m (t i) (t (i+1)))
    (old : traceAt w g (t 0) k ≤ 2) : traceAt w g (t count) (time m k count) ≤ 2 := by
  induction count with
  | zero => exact old
  | succ i ih =>
    exact one w g hw norm pos hm (cert i (Nat.lt_succ_self i))
      (ih (fun j hj => cert j (Nat.lt_succ_of_lt hj)))

theorem ordinary_climb {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (t : ℕ → ℕ) (count : ℕ)
    (cert : ∀ i < count, Step (Fintype.card X) m (t i) (t (i+1)))
    (room : t count ≤ Fintype.card X)
    (old : traceAt w g (t 0) k ≤ 2) :
    ∃ q : ℕ, 0 < q ∧ m^count * q ≤ (m+1)^count * (k + m*(m+1)) ∧
      ∀ s ≤ t count, traceAt w g s q ≤ 2 := by
  have h := chain w g hw norm pos hm t count cert old
  refine ⟨time m k count,time_pos hm hk _,?_,fun s hs => ?_⟩
  · exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (time_bound m k count)
  · exact (trace_length w g hs room (pos _) _).trans h

end Ten.Climb

#print axioms Ten.Climb.ordinary_climb
