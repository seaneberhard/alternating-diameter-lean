import Improved.Moment

/-!
# Paying for all possible images of one letter

It is enough to save a factor m at each trial. A commuting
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

lemma light_three (w : A n) (m t : ℕ) :
    3*((light w (lightCap n m t)).card:ℝ) ≤ (n:ℝ)*m :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast quota_least n m t) (Nat.cast_nonneg _)).trans
    (light_small w m t)

lemma score_price (h : Trial n m t q) (w : A n) :
    let R := light w (lightCap n m t)
    (t:ℝ)*(4*R.card/(99/100*(n:ℝ))^2) ≤ 16/10*((6*q-108:ℕ):ℝ) - 103/100*log m := by
  intro R
  have np := h.room.pos
  have rp : 0 < (quota n m t:ℝ) := Nat.cast_pos.mpr (by have := quota_least n m t;omega)
  apply le_of_mul_le_mul_left _ rp
  apply le_trans _ h.pay
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) np]
  have u : (quota n m t:ℝ)*R.card ≤ (n:ℝ)*m := light_small w m t
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ (t:ℝ)*n by positivity),
    show 0 ≤ (t:ℝ)*m*n^2 by positivity]

namespace Draw
variable {B : Finset (A n)} {μ : Babai.Law B} (h : Draw μ m t q)
include h

lemma light_bound (ht : T.card = t) (w : A n) (f g : Perm (Fin n)) :
    μ.prob (fun V => 6*q-108 ≤ (outside T (light w (lightCap n m t)) f g V).card) ≤
      1/(10000*(m:ℝ)) := by
  have np := h.trial.room.pos
  have mp := h.trial.mp
  let R := light w (lightCap n m t)
  let a : ℝ := 4*R.card/(99/100*(n:ℝ))^2
  have ap : 0 ≤ a := by unfold a;positivity
  have ht' := score_mean (T:=T) h.spread (by positivity) (by omega : 2*(6*q-108) ≤ 12*q)
    np f g R (by have := h.trial.gap;omega)
  rw [ht] at ht'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 5^(6*q-108) by positivity)
  apply le_trans ht'
  change (1+(n:ℝ)⁻¹)*(1+a)^t ≤ (5:ℝ)^(6*q-108)*(1/(10000*(m:ℝ)))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < 10000*(m:ℝ))]
  apply le_trans (b:=(20000*(m:ℝ))*(1+a)^t)
  · linarith only [mul_le_mul_of_nonneg_right h.error_le
      (show 0 ≤ (m:ℝ)*(1+a)^t by positivity)]
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) mp.ne',log_pow,log_pow]
  have z : log (1+a) ≤ a := by linarith only [log_le_sub_one_of_pos (show 0 < 1+a by positivity)]
  have cost : (t:ℝ)*a ≤ 16/10*((6*q-108:ℕ):ℝ) - 103/100*log m := score_price h.trial w
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) t),cost,
    mul_le_mul_of_nonneg_left log_five (Nat.cast_nonneg (α:=ℝ) (6*q-108)),h.trial.lower,
    h.trial.room.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20000)]

end Draw
end Diameter250.Code
