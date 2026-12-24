import Improved.SharedTrials

/-!
# Reaching a scale with a useful row count

A set of size between s/2 and 2s and a difference of size at least s/2
suffice, provided that sd/n lies in a fixed compact subinterval of the
positive real axis.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

open Build
lemma slack : 2*exp 90 ≤ Q := by
  rw [Q,←log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num)
    (exp_pos _).ne',log_exp,log_exp]
  linarith only [Real.log_two_lt_d9]

lemma slack_low : 2*Q⁻¹ ≤ exp (-90) := by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ Q_pos,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  exact slack

lemma fee_base (hn : Tall n) : 40*fine n ≤ (log (n:ℝ))⁻¹ := by
  have p := hn.plus
  rw [fine,←div_eq_mul_inv,div_le_iff₀ (by positivity),sq,←mul_assoc,inv_mul_cancel₀ p.ne',one_mul]
  linarith only [hn.L]

lemma far_end : exp (-40) ≤ 1/10^6 :=
  (exp_le_exp.mpr (by norm_num : (-40:ℝ) ≤ (1-40)/2)).trans (dropoff_bound (by norm_num))

namespace Data
variable {c : Data S}

theorem Path.conclude (h : c.Path k (State S s e)) (esc : Escape S)
    (short : (k:ℝ) ≤ 5*log (n:ℝ)) (err : e ≤ 1/2)
    (p : 0 < s) (thin : 40*s ≤ n)
    (lo : exp (-90) ≤ s*((c.d:ℝ)/n)) (hi : s*((c.d:ℝ)/n) ≤ exp 90) : False := by
  have a : c.Step (State S s e) (Done S) := by
    intro T x y m
    by_cases f : Live S T x y
    · obtain ⟨U,V,l,q,w⟩ := m f
      have t : (U.card:ℝ) ≤ 2*s := by
        linarith only [q,mul_le_mul_of_nonneg_right err p.le,p]
      have low : s ≤ 2*(#(U \ V):ℝ) := by
        linarith only [w,mul_le_mul_of_nonneg_right err p.le]
      have b : s ≤ 2*(U.card:ℝ) :=
        low.trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by norm_num))
      apply c.likely_end l (l.size f) _
      · exact_mod_cast (show (U.card:ℝ) ≤ 4*(#(U \ V):ℝ) by linarith only [t,low])
      have d0 : 0 ≤ (c.d:ℝ)/n := by positivity
      refine ⟨?_,?_,?_⟩
      · exact_mod_cast (show 20*(U.card:ℝ) ≤ n by linarith only [t,thin])
      · unfold expected
        linarith only [slack_low,lo,mul_le_mul_of_nonneg_right b d0]
      unfold expected
      linarith only [hi,slack,mul_le_mul_of_nonneg_right t d0]
    exact always c.μ fun v _ r => f (r.fewer (c.extends_set T v))
  apply (h.more a (Done.lasts S)).rules_out _ esc
  rw [Nat.cast_succ]
  linarith only [short,c.tall.L]

lemma central (c : Data S) (esc : Escape S) (high : log (n:ℝ) ≤ log (c.d:ℝ)+80) :
    False := by
  have t := c.tall
  have q := zero_lt_one.trans_le c.pos
  apply c.start.conclude esc (by simp [t.plus.le]) (by norm_num) zero_lt_one
    (by linarith only [t.huge])
  · rw [one_mul,←Real.le_log_iff_exp_le (div_pos q t.pos),log_div q.ne' t.pos.ne']
    linarith only [high]
  rw [one_mul]
  have u := c.graph.half
  apply le_trans _ (one_le_exp (by norm_num : (0:ℝ) ≤ 90))
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (by omega : c.d ≤ n)) t.pos.le

end Data

end Diameter250.Initial.Tri
