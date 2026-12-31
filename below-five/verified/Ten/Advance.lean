import Ten.Shortening
import Ten.PowerStep

/-!
# One finite trace step

This is the finite form of Lemma 3.2. The last two scalar assumptions
pay for the row argument and for the deletion of high degrees. The data
of a law consist of weights and permutations, with repetitions allowed.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


open Ten.Twist

theorem absorb {m : ℕ} (hm : 0 < m) {A E : ℝ} (h : E ≤ 1/(4*(m:ℝ))) :
    decay m * A + E ≤ max 1 ((1-1/(2*(m:ℝ))) * A) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hq := (decay_range hm).1
  have e : decay m + 1/(4*(m:ℝ)) = 1-1/(2*(m:ℝ)) := by
    unfold decay
    field_simp
    ring
  by_cases ha : A ≤ 1
  · apply le_max_of_le_left
    have h' := mul_le_mul_of_nonneg_left ha hq
    linarith [show (0:ℝ) ≤ 1/(2*(m:ℝ)) by positivity]
  · apply le_max_of_le_right
    rw [← e,add_mul]
    exact add_le_add le_rfl (h.trans (le_mul_of_one_le_right (by positivity) (le_of_not_ge ha)))

variable {K X : Type*} [Fintype K] [Fintype X] (w : K → ℝ) (g : K → Perm X)

theorem advance {t j v h m r d z B : ℕ}
    (hw : ∀ i, 0 ≤ w i) (norm : ∑ a, w a = 1)
    (short : (matrix (Fin t) w g).PosSemidef)
    (long : (matrix (Fin (t+j)) w g).PosSemidef)
    (hm : 0 < m) (slots : (m+1)*h ≤ t+j) (hh : 0 < h) (hj : j ≤ h)
    (hn : 2*(t+j) ≤ Fintype.card X)
    (ht : t ≤ v) (hv : v ≤ t+j) (speed : m * (v-t) ≤ t)
    {M D : ℝ} (hM : 1 ≤ M) (hD : 1 ≤ D)
    (old : traceAt w g t m ≤ 3)
    (new : traceAt w g (t+j) m ≤ M^j)
    (growth : (M + ((t+j:ℕ):ℝ))^(2*j) ≤ D^h)
    (cut : 0 < r) (hd : t+j ≤ d*d) (hDz : D ≤ z)
    (fee : D^(B + (t+j) / r) * cost (t+j) d z r ≤ (z:ℝ)^B)
    (small : ((v:ℝ)/((t+j:ℕ):ℝ))^(t/100) *
      (((m:ℝ)+1) * (((h:ℝ)+1)^(2 * (2*d+1)) +
      16 * (Fintype.card X : ℝ)^(2*B) * ((h:ℝ)+1)^z)) ≤ 1/(4*(m:ℝ))) :
    traceAt w g v (m+1) - 1 ≤ max 1 ((1-1/(2*(m:ℝ))) * (traceAt w g t m - 1)) := by
  have high := power_step w g hw short long hm slots hh hj (by omega)
    hM hD old new growth cut hd hDz fee
  refine (shorten w g hn long norm hm ht hv speed old).trans (absorb hm ?_)
  exact le_trans (mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ zero_le_one) high)
    (tail_nonneg _ _ _)) small

end Ten.Harmonic

#print axioms Ten.Harmonic.advance
