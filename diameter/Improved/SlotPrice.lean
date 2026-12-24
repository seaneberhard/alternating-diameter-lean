import Improved.Budget
noncomputable section
open Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {n t H A Q : ℕ}
variable (hn : Room n) (ht : Range n t) (hh : Cut n H A)
include hn ht hh

omit ht in
lemma main_price (Q : ℕ) :
    log (n:ℝ)^2*(mainPairs Q A t).card ≤ 359/100*t*(1+log (t:ℝ)) := by
  have w := main_number (hh.pos hn) Q t
  have b := pow_le_pow_left₀ (by positivity) hh.width 2
  linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (mainPairs Q A t).card),
    w,mul_le_mul_of_nonneg_left (mass_hi t) (Nat.cast_nonneg (α:=ℝ) t),
    mul_nonneg (sq_nonneg (log (n:ℝ))) (Nat.cast_nonneg (α:=ℝ) (mainPairs Q A t).card)]

lemma first_price (Q : ℕ) :
    log (n:ℝ)*(firstZero Q H A t).card ≤ 4/1000*t := by
  have p := hn.plus
  have w := first_number Q H A t
  have m := hh.rest_mass hn ht
  have b := mul_le_mul hh.lo hh.width (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (firstZero Q H A t).card),
    w,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) t),mul_nonneg p.le (Nat.cast_nonneg t)]

omit ht in
lemma both_price (Q : ℕ) :
    log (n:ℝ)*(bothZero Q H A t).card ≤ 1/1000*t := by
  have p := hn.plus
  have lo : 1000*log (n:ℝ) ≤ (H:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hh.lo 2,mul_le_mul_of_nonneg_right hn.long p.le,p]
  linarith only [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α:=ℝ) (bothZero Q H A t).card),
    both_number Q H A t]

omit hh in
lemma many_positions : 100000*log (n:ℝ) ≤ (t:ℝ) := by
  linarith only [ht.big,mul_le_mul_of_nonneg_right hn.long hn.plus.le,hn.plus]

lemma solo_price (Q : ℕ) :
    log (n:ℝ)*(solo Q A t).card ≤ 948/1000*t := by
  have w := solo_number Q A t
  linarith only [mul_le_mul_of_nonneg_right hh.width (Nat.cast_nonneg (α:=ℝ) (solo Q A t).card),
    w,hh.top,many_positions hn ht,hn.plus]

omit hn ht in
lemma bad_price : log (n:ℝ)*(bad t H).card ≤ 2/1000*t := by
  have w : 1000000*(H:ℝ)*(bad t H).card ≤ t := by exact_mod_cast bad_count t H
  linarith only [w,mul_le_mul_of_nonneg_right hh.lo (Nat.cast_nonneg (bad t H).card),
    Nat.cast_nonneg (α:=ℝ) t]

def moduli (Q H A t : ℕ) :=
  insert Q ((bad t H ∪ solo Q A t) ∪ paired Q H A t)

lemma count (Q : ℕ) :
    log (n:ℝ)^2*(moduli Q H A t).card ≤
      956/1000*t*log n + 359/100*t*(1+log (t:ℝ)) := by
  have hc : (moduli Q H A t).card ≤ ((bad t H).card + (solo Q A t).card) +
      ((mainPairs Q A t).card + (firstZero Q H A t).card + (bothZero Q H A t).card) + 1 := by
    unfold moduli paired
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (card_union_le _ _)
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have w := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hc) hn.plus.le
  push_cast at w
  have e : log (n:ℝ)*(moduli Q H A t).card ≤
      log (n:ℝ)*(mainPairs Q A t).card + 956/1000*t := by
    linarith only [w,bad_price (t:=t) hh,solo_price hn ht hh Q,first_price hn ht hh Q,
      both_price (t:=t) hn hh Q,many_positions hn ht,hn.plus]
  linarith only [mul_le_mul_of_nonneg_right e hn.plus.le,main_price (t:=t) hn hh Q]

end Diameter250.Cover
