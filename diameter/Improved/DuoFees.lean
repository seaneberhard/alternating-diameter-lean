import Improved.ProfileEnd
import Improved.DuoSize

/-!
# Paying for the final family of testing sets
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma allowance_base (hn : Tall n) :
    10^20*log (n:ℝ)*root n ≤ allowance n := by
  have p := hn.plus
  unfold allowance
  have z : 10^20 ≤ 10^20*log (log (n:ℝ)) :=
    le_mul_of_one_le_right (by norm_num) (by linarith only [hn.deep])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z p.le) (by positivity)

lemma tail_bound (hn : Tall n) :
    Kit.tailFee n ≤ 10^3*log (n:ℝ)*root n := by
  have q : (1:ℝ) ≤ root n := by exact_mod_cast (show 1 ≤ root n by have := root_big hn;omega)
  unfold Kit.tailFee
  linarith only [root_upper hn,hn.plus,mul_le_mul_of_nonneg_left q hn.plus.le]

lemma main_bill (hn : Tall n) (fee : b ≤ 100000*log (n:ℝ)) :
    Kit.profileTotal scaleK b n ≤ allowance n := by
  have y : 1 ≤ log (log (n:ℝ)) := by linarith only [hn.deep]
  have u : (Kit.turns n:ℝ) ≤ 5*log (log (n:ℝ)) := by
    unfold Kit.turns
    linarith only [y,Nat.ceil_lt_add_one (by linarith only [y] :
      0 ≤ 4*log (log (n:ℝ)))]
  have p := hn.plus
  have c : Kit.profileFee scaleK b n ≤ 10^7*log (log (n:ℝ))*log (n:ℝ) := by
    have z := mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg (α:=ℝ) (Kit.turns n))
    have w := mul_le_mul_of_nonneg_right u p.le
    unfold Kit.profileFee
    linarith only [w,z,fee,seed_cost hn,p,mul_le_mul_of_nonneg_right y p.le]
  have k := root_pos hn
  have f := mul_le_mul_of_nonneg_right c k.le
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right y p.le) k.le
  unfold Kit.profileTotal repeats tests allowance
  push_cast
  linarith only [t,f,tail_bound hn,mul_pos p k]

lemma Controls.impossible (hn : Tall n) (h : Controls S (8*r) (allowance n))
    (hr : (n:ℝ) ≤ r) (esc : Escape S) : False := by
  obtain ⟨T,c,w⟩ := h
  obtain ⟨g,hg,x,y⟩ := esc T (c.trans_lt (allowance_lt hn))
  have a : 2*anchor S ≤ 8*r := by linarith only [anchor_le hn S,hr,hn.pos]
  exact y.not_ge (w g ((show Allowed S (2*anchor S) T g from ⟨hg,x⟩).mono a Subset.rfl))

namespace Kit
variable (D : Kit S r a s scaleK b)

lemma paid (fee : b ≤ 100000*log (n:ℝ))
    (hs : (root n:ℝ) ≤ s) (cheap : D.Affordable) :
    Controls S (8*r) (allowance n) := by
  have h := D.draw.tall
  have c : (seed scaleK:ℝ) ≤ n :=
    (seed_cost h).trans (by linarith only [log_le_sub_one_of_pos h.pos])
  exact (D.finish c (wide_of_root h hs) cheap).mono (main_bill h fee)

end Kit

end Diameter250.Initial.Duo
