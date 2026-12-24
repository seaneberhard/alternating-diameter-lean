import Improved.Scales

/-!
# Pricing the bounded part

The mixed terms vanish. Only the signed estimate and the dense
Hilbert–Schmidt estimate remain, both at the larger debit.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Rates
variable {d h f : ℕ}

variable (cfg : WideSetup n k q stride) (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick)
variable {B : Finset (A n)} {ν : Law B}

include cfg

lemma retained (top : (p:ℝ)+q ≤ k+advance*q) (lo : q ≤ h) (hi : h ≤ 2*q) :
    (501/1000:ℝ)*((p:ℝ)-(min p (k-2*h):ℕ)) + (-(755/1000:ℝ)*h) ≤
    -410*(stride*q) := by
  have y : (q:ℝ) ≤ h := by exact_mod_cast lo
  have z : (h:ℝ) ≤ 2*q := by exact_mod_cast hi
  have hk : 2*h ≤ k := by have := cfg.lo;omega
  rw [Nat.cast_min,Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  unfold advance at top
  unfold stride
  rcases le_total (p:ℝ) ((k:ℝ)-2*h) with l|l
  · rw [min_eq_left l]
    linarith only [y,Nat.cast_nonneg (α:=ℝ) q]
  rw [min_eq_right l]
  linarith only [top,z,Nat.cast_nonneg (α:=ℝ) q]

lemma bounded_term (hi : h ≤ 2*q) :
    slots n h * decay n h wideDecay * (splitAt n q wideCut)⁻¹ ^ 4 ≤
      (n:ℝ)^(-410*(stride*q)) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr cfg.one
  have h2 : (h:ℝ) ≤ 2*q := by exact_mod_cast hi
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slots_le n h) (decay_nn _ _ _)) (by positivity)).trans ?_
  rw [splitAt,decay,←rpow_natCast,←rpow_add hp,←rpow_neg hp.le,
    ←rpow_mul_natCast hp.le,←rpow_add hp]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  push_cast
  unfold wideDecay wideCut stride
  linarith only [h2,Nat.cast_nonneg (α:=ℝ) q]

lemma enough_room : 16 ≤ (n:ℝ)^(stride*q) := by
  have r := cfg.excess (show 1 ≤ k from cfg.pos)
  norm_num at r
  linarith only [r]

include tiny

lemma dense_item (top : (p:ℝ)+q ≤ k+advance*q) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (lo : q ≤ h) (hi : h ≤ 2*q) :
    pieceLoss n f p h (min p (k-2*h)) (threshold n h (245/1000)) (decay n h wideDecay)
      (splitAt n q wideCut) 0 ≤ cost n (chargePins n f p) (-400*(stride*q)) := by
  have w := chargePins_nn n f p
  have t := mul_le_mul_of_nonneg_left (bounded_term cfg hi) w
  have z : 0 ≤ stride*q := by unfold stride;positivity
  have u : chargePins n f (min p (k-2*h))*threshold n h (245/1000) ≤
      cost n (chargePins n f p) (-410*(stride*q)) := by
    rw [threshold,show (1-245/1000:ℝ) = 755/1000 by norm_num]
    exact sharp_drop cfg.one (min_le_left _ _) hf (retained cfg top lo hi)
  have e := pay cfg.one w (count_patterns cfg tiny hi)
    (show stride*q + -410*(stride*q) ≤ -405*(stride*q) by linarith only [z])
    (patternLoss_nn h) u
  have b := Rates.mono cfg.one w (show -410*(stride*q) ≤ -405*(stride*q) by linarith only [z])
  have j := shift cfg.one w (enough_room cfg)
    (show stride*q+-405*(stride*q) ≤ -400*(stride*q) by linarith only [z])
  have g := nn n w (-405*(stride*q))
  change _ ≤ cost n (chargePins n f p) (-410*(stride*q)) at t
  unfold pieceLoss
  linarith only [t,b,e,j,g]

lemma dense_matrix (top : (p:ℝ)+q ≤ k+advance*q) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (tails : ∀ h, q ≤ h → h ≤ 2*q → ν.Tail (Tuples n h)
      (threshold n h (245/1000)) (decay n h wideDecay)) :
    MatrixTests ν k p q f (splitAt n q wideCut) 0
      (cost n (chargePins n f p) (-400*(stride*q))) := by
  have := cfg.lo
  intro h lo hi
  exact ⟨min p (k-2*h),_,_,min_le_left _ _,by omega,threshold_nn _ _ _,tails h lo hi,
    dense_item cfg tiny top hf lo hi⟩

lemma square_price (f p : ℕ) :
    2*chargePins n f p * (countShapes q * cost n (chargePins n f p) (-400*(stride*q))) ≤
      cost n (chargePins n f p) (-196*(stride*q))^2 := by
  have w := chargePins_nn n f p
  have z : 0 ≤ stride*q := by unfold stride;positivity
  have b := shift cfg.one w (count_shapes cfg tiny)
    (show stride*q+-400*(stride*q) ≤ -395*(stride*q) by linarith only [z])
  have e := shift cfg.one w (show 2 ≤ (n:ℝ)^(stride*q) by linarith only [enough_room cfg])
    (show stride*q+-395*(stride*q) ≤ -392*(stride*q) by linarith only [z])
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr cfg.one
  have eq : cost n (chargePins n f p) (-196*(stride*q))^2 =
      chargePins n f p * cost n (chargePins n f p) (-392*(stride*q)) := by
    rw [cost,cost,mul_pow,← rpow_mul_natCast hp.le,
      show (-196*(stride*q))*(↑(2:ℕ)) = -392*(stride*q) by push_cast;ring]
    ring
  rw [eq,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [e,b]) w

omit tiny in
lemma rate_budget : rate n k stride ≤ rate n k dampen / 4 := by
  have h : 4 ≤ (n:ℝ)^(stride*q) := four cfg
  have a := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have y : 4*(n:ℝ)^(dampen*k) ≤ (n:ℝ)^(stride*k) := by
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [←rpow_add a]
    apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
    unfold stride dampen
    linarith only [show (4:ℝ)*q ≤ k by exact_mod_cast cfg.lo,Nat.cast_nonneg (α:=ℝ) q]
  have z := inv_anti₀ (by positivity) y
  rw [mul_inv_rev,←div_eq_mul_inv] at z
  exact z

end Diameter250.Split
