import Improved.Moment
import Improved.Lucky

/-!
# Paying for all possible images of one letter

We save a factor m times n^0.094 for each false candidate. A commuting
permutation must send a letter to one of the same period.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n t m q : ℕ} {T : Finset (Fin n)}

lemma light_small (w : A n) (m t : ℕ) :
    (quota n m t:ℝ)*((light w (lightCap n m t)).card:ℝ) ≤ (n:ℝ)*m := by
  have v := light_le w (lightCap n m t)
  have z := Nat.mul_le_mul_left n (Nat.div_mul_le_self (1000000*m) (quota n m t))
  change n * (lightCap n m t * quota n m t) ≤ n*(1000000*m) at z
  exact_mod_cast (show quota n m t*(light w (lightCap n m t)).card ≤ n*m by
    nlinarith only [Nat.mul_le_mul_right (quota n m t) v,z])

lemma light_two (w : A n) (m t : ℕ) :
    2*((light w (lightCap n m t)).card:ℝ) ≤ (n:ℝ)*m :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast quota_least n m t) (Nat.cast_nonneg _)).trans
    (light_small w m t)

lemma score_price (h : Trial n m t q) (w : A n) :
    ∃ a : ℝ, 0 ≤ a ∧ (t:ℝ)*(a*(light w (lightCap n m t)).card/(99/100*(n:ℝ))^2) ≤
      log (1+a)*((6*q-108:ℕ):ℝ) - log m - 98/1000*log n := by
  obtain ⟨a,ap,pay⟩ := h.pay
  refine ⟨a,ap,?_⟩
  have np := h.room.pos
  have rp : 0 < (quota n m t:ℝ) := Nat.cast_pos.mpr (by have := quota_least n m t;omega)
  apply le_of_mul_le_mul_left _ rp
  apply le_trans _ pay
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) np]
  have u := light_small w m t
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (t:ℝ)*n*a by positivity),
    show 0 ≤ (t:ℝ)*m*n^2*a by positivity]

namespace Draw
variable {B : Finset (A n)} {μ : Babai.Law B} (h : Draw μ m t q)
include h

lemma light_bound (ht : T.card = t) (w : A n) (f g : Perm (Fin n)) :
    μ.prob (fun V => 6*q-108 ≤ (outside T (light w (lightCap n m t)) f g V).card) ≤
      1/(10000*(m:ℝ)*cost n) := by
  have np := h.trial.room.pos
  have mp := h.trial.mp
  have cp := cost_pos h.trial.room
  obtain ⟨a,ap,pay⟩ := score_price h.trial w
  let R := light w (lightCap n m t)
  let b : ℝ := a*R.card/(99/100*(n:ℝ))^2
  have bp : 0 ≤ b := by unfold b;positivity
  have ht' := score_mean (T:=T) h.spread (by positivity) (by omega : 2*(6*q-108) ≤ 12*q)
    np f g R (by have := h.trial.gap;omega) ap
  rw [ht] at ht'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1+a)^(6*q-108) by positivity)
  apply le_trans ht'
  change (1+(n:ℝ)⁻¹)*(1+b)^t ≤ (1+a)^(6*q-108)*(1/(10000*(m:ℝ)*cost n))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < 10000*(m:ℝ)*cost n)]
  apply le_trans (b:=(20000*(m:ℝ)*cost n)*(1+b)^t)
  · linarith only [mul_le_mul_of_nonneg_right h.error_le
      (show 0 ≤ (m:ℝ)*cost n*(1+b)^t by positivity)]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) cp.ne',log_mul (by norm_num) mp.ne',log_pow,log_pow]
  have z : log (1+b) ≤ b := by linarith only [log_le_sub_one_of_pos (show 0 < 1+b by positivity)]
  change (t:ℝ)*b ≤ _ at pay
  rw [cost,log_rpow np]
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) t),pay,
    h.trial.room.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20000)]

end Draw
end Diameter250.Code
