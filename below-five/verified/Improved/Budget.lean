import Improved.Dyadic
import Improved.SlotBook

/-!
# Size and length budgets for the consecutive batches

One prime costs a batch of width 2A. Two primes cost a batch of width A
each. The log cost is therefore the same in both cases.
-/
noncomputable section
open Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {n t H A Q : ℕ}

/-- The budget includes the preliminary power. -/
def capN (n : ℕ) := ⌊(n:ℝ)^(2001/1000:ℝ)⌋₊

lemma cap_le_cube (hn : 1 ≤ n) : capN n ≤ n^3 := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,←rpow_natCast (n:ℝ) 3]
  exact (Nat.floor_le (by positivity)).trans
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num))

lemma sq_le_cap (hn : 1 ≤ n) : n^2 ≤ capN n := by
  rw [capN,Nat.le_floor_iff (by positivity),Nat.cast_pow,←rpow_natCast (n:ℝ) 2]
  exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)

structure Range (n t : ℕ) : Prop where
  big : log (n:ℝ)^2 ≤ (t:ℝ)
  small : log (t:ℝ) ≤ 51/100 * log (n:ℝ)
  le : t ≤ n
  pos : 0 < t

structure Cut (n H A : ℕ) : Prop where
  dyadic : Babai.Lengths.Scale H
  lo : 5/10000 * log (n:ℝ) ≤ (H:ℝ)
  hi : (H:ℝ) ≤ 1/1000 * log (n:ℝ)
  big : 1000000000000 ≤ H
  width : 528/1000 * log (n:ℝ) ≤ (A:ℝ)
  top : (A:ℝ) ≤ 5281/10000 * log (n:ℝ)
  harmonic : 1000000 ≤ mass H

def Enough (n : ℕ) : Prop := exp (10^8) ≤ log (n:ℝ)

lemma cut_exists (hn : Room n) (e : Enough n) : ∃ H A : ℕ, Cut n H A := by
  have l := hn.long
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near
    (by linarith only [l] : 1 ≤ 1/1000 * log (n:ℝ)) (by norm_num : (1:ℝ) < 2)
  rw [pow_succ] at hj
  have lo : 5/10000 * log (n:ℝ) ≤ ((2^i:ℕ):ℝ) := by push_cast; linarith
  refine ⟨2^i,⌈528/1000 * log (n:ℝ)⌉₊,⟨i,rfl⟩,lo,?_,?_,Nat.le_ceil _,?_,?_⟩
  · push_cast; exact hi
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast at *
    linarith only [lo,l]
  · have lp := hn.plus
    linarith only [l,Nat.ceil_lt_add_one (by positivity : 0 ≤ 528/1000 * log (n:ℝ))]
  apply le_trans _ (mass_lo _)
  have r : 0 < log (n:ℝ) := hn.plus
  have ll := Real.log_le_log (by positivity : (0:ℝ)<exp (10^8)) e
  rw [log_exp] at ll
  have q := log_le_log (by positivity : 0 < 5/10000*log (n:ℝ))
    (lo.trans (le_add_of_nonneg_right zero_le_one))
  rw [show (5:ℝ)/10000=(2000:ℝ)⁻¹ by norm_num,log_mul (by norm_num) r.ne',log_inv] at q
  linarith only [q,ll,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2000)]

lemma Cut.pos (hh : Cut n H A) (hn : Room n) : 0 < A := by
  have p := hn.plus
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hh.width)

lemma Cut.cost {b N : ℕ} (hH : Cut n H A) (hn : Room n) (ht : Range n t)
    (hb : 0 < b) (hprice : (b:ℝ)*t ≤ (n:ℝ)^(805/1000:ℝ))
    (hN : capN n / b ≤ N) :
    2^(8*H)*4^(2*fee A)*t ≤ N := by
  have np := hn.pos
  have tp := ht.pos
  have bp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have e : (fee A:ℝ) ≤ 428/1000*log (n:ℝ) := by
    have c : 100*(fee A:ℝ) ≤ 81*A+10^18 := by
      exact_mod_cast (show 100*fee A ≤ 81*A+10^18 by unfold fee; omega)
    linarith only [c,hH.top,hn.long]
  have z := Real.log_le_log (by positivity) hprice
  rw [log_mul bp.ne' (by positivity),log_rpow np] at z
  apply le_trans _ hN
  rw [Nat.le_div_iff_mul_le hb,capN,Nat.le_floor_iff (by positivity)]
  push_cast
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_rpow np,
    show (4:ℝ)=2^2 by norm_num,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg H),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (fee A)),hH.hi,e,z,hn.plus]

lemma Cut.rest_mass (c : Cut n H A) (hn : Room n) (ht : Range n t) :
    1000000*(∑ z ∈ rest H t, (z:ℝ)⁻¹) ≤ log (n:ℝ) := by
  have hp := c.dyadic.pos
  have tp := ht.pos
  have l := hn.long
  apply (mul_le_mul_of_nonneg_right c.harmonic (by positivity :
    0 ≤ ∑ z ∈ rest H t, (z:ℝ)⁻¹)).trans
  apply (mass_rest H t).trans
  apply (mass_hi _).trans
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  linarith only [ht.small,c.hi,l,log_le_sub_one_of_pos (by positivity : 0 < (H:ℝ))]

end Diameter250.Cover
