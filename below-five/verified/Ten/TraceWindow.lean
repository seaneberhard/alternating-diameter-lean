import Ten.Advance

/-!
# Scalar assumptions for a trace step

M pays for one extra letter in the moment of fixed points.
The same data work in the ordinary and accelerated arguments.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Climb

open Ten.Twist

structure Window (n m t v : ℕ) (M : ℝ) where
  j : ℕ
  h : ℕ
  d : ℕ
  r : ℕ
  z : ℕ
  B : ℕ
  D : ℝ
  slots : (m+1)*h ≤ t+j
  cap : j ≤ h
  extra : 0 < j
  space : 2*(t+j) ≤ n
  start : t ≤ v
  stop : v ≤ t+j
  speed : m*(v-t) ≤ t
  unit : 1 ≤ D
  growth : (M + ((t+j:ℕ):ℝ))^(2*j) ≤ D^h
  cut : 0 < r
  root : t+j ≤ d*d
  bound : D ≤ z
  fee : D^(B + (t+j)/r) * cost (t+j) d z r ≤ (z:ℝ)^B
  tail : ((v:ℝ)/((t+j:ℕ):ℝ))^(t/100) *
      (((m:ℝ)+1) * (((h:ℝ)+1)^(2 * (2*d+1)) +
        16 * (n:ℝ)^(2*B) * ((h:ℝ)+1)^z)) ≤ 1/(4*(m:ℝ))

variable {I X : Type*} [Fintype I] [Fintype X] (w : I → ℝ) (g : I → Perm X)
  (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1)
  (pos : ∀ t, (matrix (Fin t) w g).PosSemidef)

include hw norm pos

theorem run_window {m t v : ℕ} {M : ℝ}
    (hm : 0 < m) (hM : 1 ≤ M) (a : Window (Fintype.card X) m t v M)
    (old : traceAt w g t m ≤ 3) (more : traceAt w g (t+a.j) m ≤ M^a.j) :
    traceAt w g v (m+1) - 1 ≤ max 1 ((1-1/(2*(m:ℝ))) * (traceAt w g t m - 1)) :=
  Harmonic.advance w g hw norm (pos t) (pos _) hm a.slots (a.extra.trans_le a.cap)
    a.cap a.space a.start a.stop a.speed hM a.unit old more a.growth a.cut a.root
    a.bound a.fee a.tail

end Ten.Climb

#print axioms Ten.Climb.run_window
