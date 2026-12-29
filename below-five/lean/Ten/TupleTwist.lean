import Ten.TupleDiagonal
import Ten.TwistBound

/-!
# The finite twisted trace theorem on injective tuples

The two positive matrices and the ordinary traces are the only inputs
concerning the measure. The other inequalities are explicit parameter
conditions. The conclusion is multiplied through by h! so no convention
about normalization of finite expectations is needed.
-/

open Finset Equiv
open scoped Classical MatrixOrder
noncomputable section
namespace Ten.Twist

variable {I X : Type*} [Fintype I] [Fintype X]
    (w : I → ℝ) (g : I → Perm X) (hw : ∀ i, 0 ≤ w i)
    {t j h m d z B : ℕ} (hh : 0 < h) (hj : j ≤ h) (hl : h ≤ t+j)
    (hn : t+j ≤ Fintype.card X) (short : (matrix (Fin t) w g).PosSemidef)
    (long : (matrix (Fin (t+j)) w g).PosSemidef)
    {M D : ℝ} (hm : 1 ≤ M) (hD : 1 ≤ D)
    (old : mom w (fun i => fixed (g i)) t ≤ 3)
    (new : mom w (fun i => fixed (g i)) (t+j) ≤ M^j)
    (growth : (M + ((t+j:ℕ):ℝ))^(2*j) ≤ D^h)

include hw hh hj hl hn short hm hD old new growth in
theorem few_tuples (B : ℕ) :
    Few (pre (Fin (t+j)) X) (matrix (Fin (t+j)) w g) h B D
      (16 * (Fintype.card X : ℝ)^(2*B)) := by
  have smaller (k : ℕ) (hk : k ≤ t) : mom w (fun i => fixed (g i)) k ≤ 3 := by
    have e := monotone w g short
      (by rw [Fintype.card_fin]; omega) k (by rwa [Fintype.card_fin])
    rw [Fintype.card_fin] at e
    exact e.trans old
  intro u hu p hp hb
  have e := deleted _ w g hw p hp (by rw [Fintype.card_fin];omega)
  rw [Fintype.card_fin] at e
  have hX : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card X)
  have he := interpolate w (fun i => fixed (g i)) hw hm smaller new hD growth hj hh u
  refine (pow_le_pow_left₀ e.1 e.2 2).trans ?_
  rw [mul_pow,← pow_mul]
  calc
    _ ≤ (Fintype.card X : ℝ)^(2*B) * (16 * D^(h-u)) :=
      mul_le_mul (pow_le_pow_right₀ hX (by omega)) he (by positivity) (by positivity)
    _ = _ := by ring

include hw hh hj hn short long hm hD old new growth in
theorem tuples (cut : 0 < m) (hd : t+j ≤ d*d) (hDz : D ≤ z)
    (fee : D^(B + (t+j) / m) * cost (t+j) d z m ≤ (z:ℝ)^B)
    (r : Fin (t+j) → Prop) [DecidablePred r] (slots : Fintype.card {x // r x} = h) :
    ∑ p : Perm {x // r x}, (value (Fin (t+j)) w g (Perm.ofSubtype p))^2 ≤
      16 * (Fintype.card X : ℝ)^(2*B) * ((h : ℝ)+1)^z * Fintype.card (Perm {x // r x}) := by
  have large : h ≤ t+j := by
    rw [← slots]
    exact (Fintype.card_subtype_le r).trans_eq (Fintype.card_fin (t+j))
  have few := few_tuples w g hw hh hj large hn short hm hD old new growth B
  refine averaged _ _ long (matrix_inv _ w g) cut (d:=d) ?_ (by positivity)
    hD hDz ?_ few r slots
  · rwa [Fintype.card_fin]
  · rwa [Fintype.card_fin]

end Ten.Twist

#print axioms Ten.Twist.tuples
