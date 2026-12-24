import Improved.Width

/-!
# Error estimates at the selected degree
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma log_square (hn : Tall n) : log (n:ℝ)^2 ≤ n :=
  (pow_le_pow_right₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ))
    (by decide : 2 ≤ 10)).trans (hn.spare.trans
      (Real.rpow_le_self_of_one_le hn.one.le (by norm_num)))

lemma inv_log (hn : Tall n) : 1/(n:ℝ) ≤ 1/log (n:ℝ)^2 :=
  one_div_le_one_div_of_le (sq_pos_of_pos hn.plus) (log_square hn)

lemma root_inverse (hn : Tall n) : 20/log (n:ℝ) ≤ 1/(4*root n) := by
  have k : (15000:ℝ) ≤ root n := by exact_mod_cast root_big hn
  have kp := root_pos hn
  rw [div_le_div_iff₀ hn.plus (by positivity)]
  linarith only [root_upper hn,mul_le_mul_of_nonneg_right k kp.le,k]

lemma log_fine (hn : Tall n) : 2/log (n:ℝ)^2 ≤ 20/log (n:ℝ) := by
  have p := hn.plus
  rw [div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul_of_nonneg_left (by linarith only [hn.long] :
    1 ≤ log (n:ℝ)) p.le,p]

lemma small_error (hn : Tall n) (h : e ≤ 1/(2*root n)) : e ≤ 1/100 := by
  have k : (15000:ℝ) ≤ root n := by exact_mod_cast root_big hn
  exact h.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [k]))

namespace Width
variable (w : Width n a j s)
include w

lemma power_big : log (n:ℝ) ≤ a^j := by
  apply (log_le_log_iff w.tall.plus (pow_pos w.base _)).mp
  rw [log_pow]
  linarith only [w.tall.long,w.tall.logs,w.reach]

lemma long_scale (hj : 2 ≤ j) : 10000 ≤ s := by
  have l := w.far hj
  apply (log_le_log_iff (by norm_num) w.plus).mp
  have h : (10000:ℝ) ≤ 2^14 := by norm_num
  have c := log_le_log (by norm_num) h
  rw [log_pow] at c
  push_cast at c
  linarith only [c,log_two_lt_d9,l]

lemma total_loss :
    j*(2/log (n:ℝ)^2+1/n)+1/a^j ≤ 20/log (n:ℝ) := by
  have p := w.tall.plus
  have q : 2/log (n:ℝ)^2+1/n ≤ 3/log (n:ℝ)^2 := by
    have f := inv_log w.tall
    simp only [div_eq_mul_inv] at f ⊢
    linarith only [f]
  have t := mul_le_mul w.steps q (by positivity) (by positivity)
  have u := one_div_le_one_div_of_le p w.power_big
  rw [show 4*log (n:ℝ)*(3/log (n:ℝ)^2) = 12/log (n:ℝ) by field_simp;ring] at t
  simp only [div_eq_mul_inv] at t u ⊢
  linarith only [t,u,inv_pos.mpr p]

lemma both (h : e ≤ 20/log (n:ℝ)) :
    e ≤ 1/100 ∧ (1000*(root n:ℝ) ≤ s → e ≤ 1/(2*root n)) := by
  have p := root_pos w.tall
  have u := h.trans (root_inverse w.tall)
  have t := u.trans (one_div_le_one_div_of_le
    (by positivity : (0:ℝ) < 2*root n) (by linarith only [p]))
  exact ⟨small_error w.tall t,fun _ => t⟩

lemma both_large (hj : 2 ≤ j) (h : e ≤ 20/log (n:ℝ)+4/s) :
    e ≤ 1/100 ∧ (1000*(root n:ℝ) ≤ s → e ≤ 1/(2*root n)) := by
  have p := root_pos w.tall
  have q := root_inverse w.tall
  constructor
  · have c := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
      (by norm_num) (w.long_scale hj)
    have l : 15000 ≤ (root n:ℝ) := by exact_mod_cast root_big w.tall
    have t : 1/(4*(root n:ℝ)) ≤ 1/1000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [l])
    linarith only [h,q,c,t]
  intro hs
  have t : 4/s ≤ 1/(4*root n) :=
    (div_le_div_iff₀ w.plus (by positivity)).mpr (by linarith only [hs,p])
  have a : 1/(4*(root n:ℝ))+1/(4*root n) = 1/(2*root n) := by field_simp;ring
  linarith only [a,h,t,q]

end Width

end Diameter250.Initial.Duo
