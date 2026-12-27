import Faster.Packing
import Faster.PairWeight

/-! Transport on ordered pairs. The weight estimate uses the small ball
at radius n^0.001. Its logarithmic packing cost fits in the remaining
factor n^0.001. -/

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster

private lemma pair_ball_count {n : ℕ} {S : Finset (A n)} {r : ℝ}
    (hn : Room n) (rich : Later.Rich S r) :
    (n:ℝ)^3 ≤ ((ball S r).card:ℝ) := by
  rw [← Real.log_le_log_iff (pow_pos hn.pos _) (Vtlean.NonVN.card_pos S r),
    Real.log_pow, Nat.cast_ofNat]
  have h : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  refine le_trans ?_ rich
  calc
    _ ≤ log (n:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hn.L]) hn.plus.le
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

private lemma pair_space_count {n L : ℕ} (hn : Room n) (low : 4*log (n:ℝ) ≤ L) :
    (Fintype.card (Tuples n 2):ℝ) ≤ 2^L := by
  have card : (Fintype.card (Tuples n 2):ℝ) ≤ (n:ℝ)^2 := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n 2
  apply card.trans
  rw [← Real.log_le_log_iff (pow_pos hn.pos _) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith only [low, mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) L)]

private lemma pair_radius {n L : ℕ} {W : ℝ} (hn : Room n)
    (lim : (L:ℝ) < 4*log (n:ℝ)+1)
    (total : W ≤ 2*(n:ℝ)^(1608/1000:ℝ)) :
    (4*(L:ℝ)+4)*(n:ℝ)^(1/1000:ℝ)*(2*W+2) ≤ (n:ℝ)^(161/100:ℝ) := by
  have h : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have budget : 6*(4*(L:ℝ)+4) ≤ log (n:ℝ)^10 := by
    apply le_trans _ (pow_le_pow_right₀ h (by decide : 2 ≤ 10))
    linarith only [lim,hn.L,mul_le_mul_of_nonneg_right hn.L hn.plus.le]
  have mass : 2*W+2 ≤ 6*(n:ℝ)^(1608/1000:ℝ) := by
    linarith only [total, one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 1608/1000)]
  calc
    _ ≤ (4*(L:ℝ)+4)*(n:ℝ)^(1/1000:ℝ)*(6*(n:ℝ)^(1608/1000:ℝ)) :=
      mul_le_mul_of_nonneg_left mass (by positivity)
    _ = (6*(4*(L:ℝ)+4))*(n:ℝ)^(1/1000+1608/1000:ℝ) := by
      rw [Real.rpow_add hn.pos]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right budget (Real.rpow_pos_of_pos hn.pos _).le).trans
      (hn.power (x:=1/1000+1608/1000) (y:=161/100) (by norm_num))

theorem pair_transport {n : ℕ} {S : Finset (A n)} (hn : Room n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (rich : Later.Rich S ((n:ℝ)^(1/1000:ℝ)))
    (sep : XIII.Separated804 S ((n:ℝ)^(231/100:ℝ))) :
    Reaches (ball S ((n:ℝ)^(161/100:ℝ))) (Tuples n 2) := by
  let L := ⌈4*log (n:ℝ)⌉₊
  have p : 0 < 4*log (n:ℝ) := mul_pos (by norm_num) hn.plus
  have hl : 0 < L := Nat.ceil_pos.mpr p
  have size := pair_space_count (L:=L) hn (Nat.le_ceil _)
  have hr : 1 ≤ (n:ℝ)^(1/1000:ℝ) := one_le_rpow hn.one.le (by norm_num)
  obtain ⟨w,wn,hm,total⟩ := pair_weight hn (pair_ball_count hn rich) sep
  apply (packing (w:=w) gen hr hl size wn hm).mono
  exact ball_mono (pair_radius (L:=L) hn (Nat.ceil_lt_add_one p.le) total)

end Diameter250.Faster
end
