import Ten.TraceStep
import Ten.TuplePowers

/-!
# Increasing a matrix power at a longer tuple length

The only inputs about the law are positivity at two lengths, the two
trace bounds at the old power and nonnegative weights. The scalar
choices are those of the finite twisted trace theorem.
-/

open Finset Equiv Matrix
open scoped Classical MatrixOrder
noncomputable section
namespace Ten.Twist

variable {I X : Type*} [Fintype I] [Fintype X] (w : I → ℝ) (g : I → Perm X)

def traceAt (a k : ℕ) := ((matrix (Fin a) w g)^k).trace

theorem word_mom (a k : ℕ) :
    traceAt w g a k =
      mom (wordWeight w k) (fun v => fixed (wordAction g k v)) a := by
  have h := diagonal_sum (Ω:=Fin a) (wordWeight w k) (wordAction g k)
  rw [Fintype.card_fin] at h
  rw [traceAt,word_power]
  exact h

theorem power_step {t j h m r d z B : ℕ}
    (hw : ∀ i, 0 ≤ w i)
    (short : (matrix (Fin t) w g).PosSemidef)
    (long : (matrix (Fin (t+j)) w g).PosSemidef)
    (hm : 0 < m) (slots : (m+1)*h ≤ t+j) (hh : 0 < h) (hj : j ≤ h)
    (hn : t+j ≤ Fintype.card X)
    {M D : ℝ} (hM : 1 ≤ M) (hD : 1 ≤ D)
    (old : traceAt w g t m ≤ 3)
    (new : traceAt w g (t+j) m ≤ M^j)
    (growth : (M + ((t+j:ℕ):ℝ))^(2*j) ≤ D^h)
    (cut : 0 < r) (hd : t+j ≤ d*d) (hDz : D ≤ z)
    (fee : D^(B + (t+j) / r) * cost (t+j) d z r ≤ (z:ℝ)^B) :
    traceAt w g (t+j) (m+1) ≤ ((m:ℝ)+1) * (((h:ℝ)+1)^(2 * (2*d+1)) +
      16 * (Fintype.card X : ℝ)^(2*B) * ((h:ℝ)+1)^z) := by
  rw [word_mom] at old new
  have h := short.pow m
  rw [word_power] at h
  exact step _ _ _ long (matrix_inv _ w g) (word_power _ w g m) (word_nonneg w hw m) h
    hm slots hh hj hn hM hD old new growth cut hd hDz fee

end Ten.Twist

#print axioms Ten.Twist.power_step
