import Ten.Advance

/-!
# One ordinary step without an additional trace hypothesis

The ordinary climb uses the bound of n choices for every extra fixed
letter. No uniform gap between the logarithmic tuple height and one is
required in this finite result.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


open Ten.Twist

variable {K X : Type*} [Fintype K] [Fintype X] (w : K → ℝ) (g : K → Perm X)

theorem cost_per_letter (hw : ∀ i, 0 ≤ w i) (t j m : ℕ) :
    traceAt w g (t+j) m ≤ (Fintype.card X:ℝ)^j * traceAt w g t m := by
  rw [word_mom,word_mom]
  unfold mom
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (word_nonneg w hw m v)
  apply Ten.Involution.extra
  rw [Nat.cast_le]
  exact Fintype.card_subtype_le _

theorem ordinary {t j v h m r d z B : ℕ}
    (hw : ∀ i, 0 ≤ w i) (norm : ∑ a, w a = 1)
    (short : (matrix (Fin t) w g).PosSemidef)
    (long : (matrix (Fin (t+j)) w g).PosSemidef)
    (hm : 0 < m) (slots : (m+1)*h ≤ t+j) (hj : j ≤ h) (hj' : 0 < j)
    (hn : 2*(t+j) ≤ Fintype.card X)
    (ht : t ≤ v) (hv : v ≤ t+j) (speed : m * (v-t) ≤ t)
    {D : ℝ} (hD : 1 ≤ D)
    (old : traceAt w g t m ≤ 2)
    (growth : (2 * (Fintype.card X:ℝ) + ((t+j:ℕ):ℝ))^(2*j) ≤ D^h)
    (cut : 0 < r) (hd : t+j ≤ d*d) (hDz : D ≤ z)
    (fee : D^(B + (t+j) / r) * cost (t+j) d z r ≤ (z:ℝ)^B)
    (small : ((v:ℝ)/((t+j:ℕ):ℝ))^(t/100) *
      (((m:ℝ)+1) * (((h:ℝ)+1)^(2 * (2*d+1)) +
      16 * (Fintype.card X : ℝ)^(2*B) * ((h:ℝ)+1)^z)) ≤ 1/(4*(m:ℝ))) :
    traceAt w g v (m+1) ≤ 2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast (show 1 ≤ Fintype.card X by omega)
  have new : traceAt w g (t+j) m ≤ (2*(Fintype.card X:ℝ))^j := by
    refine (cost_per_letter w g hw _ _ _).trans ?_
    rw [mul_pow,mul_comm (2^j)]
    exact mul_le_mul_of_nonneg_left (old.trans (le_self_pow₀ (by norm_num) hj'.ne')) (by positivity)
  have step := advance w g hw norm short long hm slots (by omega) hj hn ht hv speed
    (by linarith : 1 ≤ 2*(Fintype.card X:ℝ)) hD (by linarith) new growth cut hd hDz fee small
  have hq : 0 ≤ (1:ℝ)-1/(2*m) := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h := mul_le_mul_of_nonneg_left (show traceAt w g t m - 1 ≤ 1 by linarith) hq
  have he : (1-1/(2*(m:ℝ))) * (traceAt w g t m - 1) ≤ 1 := by
    linarith [show 0 ≤ (1:ℝ)/(2*m) by positivity]
  rw [max_eq_left he] at step
  linarith

end Ten.Harmonic

#print axioms Ten.Harmonic.ordinary
