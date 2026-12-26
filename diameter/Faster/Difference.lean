import Faster.Compare
import Improved.Scale

/-! §6. The marked positions alone pay the loss in the fourth moment
tail. We keep the square of the prefix density in the conclusion. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Direct

variable {n k i j p q : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}

private lemma two_price13 (hn : Diameter250.Room n) :
    2 ≤ (n:ℝ)^(1/20000:ℝ) := by
  have h : 2 ≤ log (n:ℝ) := by linarith only [hn.L]
  have a : 2 ≤ log (n:ℝ)^10 :=
    (by norm_num : (2:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) h 10)
  exact (a.trans (Diameter250.Room.spare hn)).trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

private lemma difference_price13 (hn : Diameter250.Room n) (hk : 10000 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hp : p ≤ k) {f : ℝ} (many : (n:ℝ)^(499/1000:ℝ) ≤ f) :
    14 * precision n k * ((n:ℝ)/f)^p + 6 * (2:ℝ)^p * (n:ℝ)^(-(350/1000:ℝ)*k) ≤
      (n:ℝ)^(-(349/1000:ℝ)*k) := by
  have np := hn.pos
  have fp := (rpow_pos_of_pos np _).trans_le many
  have kr : 10000 ≤ (k:ℝ) := by exact_mod_cast hk
  have pr : (p:ℝ) ≤ k := Nat.cast_le.mpr hp
  let R := (n:ℝ)^(-(3495/10000:ℝ)*k)
  have r0 : 0 ≤ R := by unfold R; positivity
  have low : precision n k * ((n:ℝ)/f)^p ≤ R := by
    have step : (n:ℝ)/f ≤ (n:ℝ)^((1:ℝ)-499/1000) := by
      rw [rpow_sub np, rpow_one]
      exact div_le_div_of_nonneg_left np.le (rpow_pos_of_pos np _) many
    have he : 0 ≤ precision n k := by unfold precision; positivity
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step p) he).trans ?_
    unfold precision R
    rw [← rpow_natCast (n:ℝ) (10*k), ← rpow_neg np.le, ← rpow_mul_natCast np.le,
      ← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    push_cast
    linarith only [pr,kr]
  have high : (2:ℝ)^p * (n:ℝ)^(-(350/1000:ℝ)*k) ≤ R := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (two_price13 hn) p)
      (by positivity : 0 ≤ (n:ℝ)^(-(350/1000:ℝ)*k))).trans ?_
    unfold R
    rw [← rpow_mul_natCast np.le, ← rpow_add np]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [pr,kr])
  have c : 20 ≤ (n:ℝ)^(2/1000:ℝ) := (show 20 ≤ (k:ℝ) by linarith only [kr]).trans small
  rw [mul_assoc (14:ℝ), mul_assoc (6:ℝ)]
  calc
    _ ≤ 14*R + 6*R := add_le_add (mul_le_mul_of_nonneg_left low (by norm_num))
      (mul_le_mul_of_nonneg_left high (by norm_num))
    _ = 20*R := by ring
    _ ≤ (n:ℝ)^(2/1000:ℝ)*R := mul_le_mul_of_nonneg_right c r0
    _ ≤ _ := by
      unfold R
      rw [← rpow_add np]
      exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [kr])

/-- The signed fourth tensor for the joint event, with the indicator
left unnormalised for comparison with the Gram matrix. -/
theorem positive_difference13 (hn : Diameter250.Room n) (hk : start n ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hq : q = (146*k+999)/1000)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (hv : ν.Mixes (Tuples n k) 0)
    (F : Finset (Fin n)) (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (P : Tuples n (i+j)) {u : Tuples n q → ℝ}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    (μ.independent μ).mean (fun t => energy (delta μ ν (jointEvent P F t) u)) ≤
      (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^(-(349/1000:ℝ)*k) := by
  have big := hn.start_low.trans hk
  have fit : 2*k ≤ F.card := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    refine (mul_le_mul (two_price13 hn) small (by positivity) (by positivity)).trans
      (le_trans ?_ many)
    rw [← rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  have large := fit.trans (card_finset_fin_le F)
  have bound := marker_difference_fast hn big large small hq hi hj hm hv F many P hu norm off
  exact bound.trans (mul_le_mul_of_nonneg_left
    (difference_price13 (p:=i+j) hn big small (by omega) many) (sq_nonneg _))

end Babai.Alt.Reading
end
