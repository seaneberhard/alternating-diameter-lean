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

variable {phase : ScalePoint}
variable (cfg : WideSetup n k q (stride phase)) (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick)
variable {B : Finset (A n)} {ν : Law B}

include cfg

lemma retained (top : (p:ℝ)+q ≤ k+(advance phase)*q) (lo : q ≤ h) (hi : h ≤ 2*q) :
    (501/1000:ℝ)*((p:ℝ)-(min p (k-2*h):ℕ)) + (-(762/1000:ℝ)*h) ≤
    -394*((stride phase)*q) := by
  have y : (q:ℝ) ≤ h := by exact_mod_cast lo
  have z : (h:ℝ) ≤ 2*q := by exact_mod_cast hi
  have hk : 2*h ≤ k := by have := cfg.lo;omega
  rw [Nat.cast_min,Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  unfold advance at top
  unfold stride
  rcases le_total (p:ℝ) ((k:ℝ)-2*h) with l|l
  · rw [min_eq_left l]
    linarith only [(phase.product q).2,y,Nat.cast_nonneg (α:=ℝ) q]
  rw [min_eq_right l]
  linarith only [(phase.product q).2,(phase.product q).1,top,z,Nat.cast_nonneg (α:=ℝ) q]

lemma slot_discount :
    (slots n q)⁻¹ ≤ (n:ℝ)^(((stride phase)-1)*q) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have sz := cfg.large
  have lo := cfg.lo
  have b : 2 ≤ (n:ℝ)^(stride phase) := le_trans (by norm_num) cfg.high
  have w := div_le_div_of_nonneg_left hp.le (by norm_num : (0:ℝ) < 2) b
  have c := (pow_le_pow_left₀ (by positivity) w q).trans (slots_pow (by omega : 2*q ≤ n))
  rw [show (n:ℝ)/(n:ℝ)^(stride phase) = (n:ℝ)^(1-(stride phase)) by rw [rpow_sub hp,rpow_one],
    ←rpow_mul_natCast hp.le] at c
  rw [show ((stride phase)-1)*q = -((1-(stride phase))*q) by ring,rpow_neg hp.le]
  exact inv_anti₀ (by positivity) c

lemma bounded_term (top : (p:ℝ)+q ≤ k+(advance phase)*q) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (hi : h ≤ 2*q) :
    heavyFee n f (min p (k-q)) q h (decay n h wideDecay) (splitAt n q (wideCut phase)) ≤
      cost n (chargePins n f p) (-379*((stride phase)*q)) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr cfg.one
  have h2 : (h:ℝ) ≤ 2*q := by exact_mod_cast hi
  have t : (p:ℝ)-(min p (k-q):ℕ) ≤ (advance phase)*q := by
    have := cfg.lo
    rw [Nat.cast_min,Nat.cast_sub (by omega : q ≤ k)]
    rcases le_total (p:ℝ) (k-q:ℝ) with g|g
    · rw [min_eq_left g,sub_self];unfold advance; linarith only [(phase.product q).2,Nat.cast_nonneg (α:=ℝ) q]
    rw [min_eq_right g];linarith only [top]
  have w : 2 ≤ (n:ℝ)^((stride phase)*q) := le_trans (by norm_num) (four cfg)
  have sn (i : ℕ) : 0 ≤ slots n i := by unfold slots;positivity
  have price := mul_le_mul w (slot_discount cfg)
    (inv_nonneg.mpr (sn _)) (by positivity)
  have j := mul_le_mul price
    (mul_le_mul_of_nonneg_right (slots_le n h) (decay_nn n h wideDecay))
    (mul_nonneg (sn _) (decay_nn _ _ _)) (by positivity)
  have v := mul_le_mul_of_nonneg_right j
    (sq_nonneg (splitAt n q (wideCut phase))⁻¹)
  have g := mul_le_mul_of_nonneg_left v (chargePins_nn n f (min p (k-q)))
  unfold heavyFee
  rw [mul_assoc (chargePins ..),mul_assoc (chargePins ..),mul_assoc (chargePins ..)]
  refine g.trans ?_
  rw [splitAt,decay,←rpow_natCast,←rpow_add hp,←rpow_add hp,←rpow_add hp,
    ←rpow_neg hp.le,←rpow_mul_natCast hp.le,←rpow_add hp]
  apply sharp_drop cfg.one (min_le_left _ _) hf
  push_cast
  unfold wideDecay wideCut stride
  unfold advance at t
  push_cast at t
  linarith only [(phase.product q).1,(phase.product q).2,t,h2,Nat.cast_nonneg (α:=ℝ) q]

lemma enough_room : 16 ≤ (n:ℝ)^((stride phase)*q) := by
  have r := cfg.excess (show 1 ≤ k from cfg.pos)
  norm_num at r
  linarith only [r]

include tiny

lemma dense_item (top : (p:ℝ)+q ≤ k+(advance phase)*q) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (lo : q ≤ h) (hi : h ≤ 2*q) :
    bothFee n f (min p (k-2*h)) (min p (k-q)) q h (threshold n h (238/1000)) (decay n h wideDecay)
      (splitAt n q (wideCut phase)) ≤ cost n (chargePins n f p) (-378*((stride phase)*q)) := by
  have w := chargePins_nn n f p
  have t := bounded_term cfg top hf hi
  have z : 0 ≤ (stride phase)*q := by exact mul_nonneg cfg.ep.le (Nat.cast_nonneg _)
  have u : chargePins n f (min p (k-2*h))*threshold n h (238/1000) ≤
      cost n (chargePins n f p) (-394*((stride phase)*q)) := by
    rw [threshold,show (1-238/1000:ℝ) = 762/1000 by norm_num]
    exact sharp_drop cfg.one (min_le_left _ _) hf (retained cfg top lo hi)
  have e := pay cfg.one w (count_patterns cfg tiny hi)
    (show 15*stride phase*q + -394*((stride phase)*q) ≤ -379*((stride phase)*q) by linarith only [z])
    (patternLoss_nn h) u
  have b := Rates.mono cfg.one w (show -379*((stride phase)*q) ≤ -379*((stride phase)*q) by linarith only [z])
  have j := shift cfg.one w (enough_room cfg)
    (show (stride phase)*q+-379*((stride phase)*q) ≤ -378*((stride phase)*q) by linarith only [z])
  have g := nn n w (-379*((stride phase)*q))
  change _ ≤ cost n (chargePins n f p) (-379*((stride phase)*q)) at t
  unfold bothFee
  linarith only [t,b,e,j,g]

lemma dense_matrix (top : (p:ℝ)+q ≤ k+(advance phase)*q) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (tails : ∀ h, q ≤ h → h ≤ 2*q → ν.Tail (Tuples n h)
      (threshold n h (238/1000)) (decay n h wideDecay)) :
    LightTests ν k p q f (splitAt n q (wideCut phase))
      (cost n (chargePins n f p) (-378*((stride phase)*q))) := by
  have := cfg.lo
  intro h lo hi
  exact ⟨min p (k-2*h),min p (k-q),_,_,min_le_left _ _,by omega,min_le_left _ _,by omega,
    threshold_nn _ _ _,tails h lo hi,
    dense_item cfg tiny top hf lo hi⟩

lemma square_price (f p : ℕ) :
    2*chargePins n f p * (countShapes q * cost n (chargePins n f p) (-378*((stride phase)*q))) ≤
      cost n (chargePins n f p) (-186*((stride phase)*q))^2 := by
  have w := chargePins_nn n f p
  have z : 0 ≤ (stride phase)*q := mul_nonneg cfg.ep.le (Nat.cast_nonneg _)
  have b := shift cfg.one w (count_shapes cfg tiny)
    (show 5*(stride phase)*q+-378*((stride phase)*q) ≤ -373*((stride phase)*q) by linarith only [z])
  have e := shift cfg.one w (show 2 ≤ (n:ℝ)^((stride phase)*q) by linarith only [enough_room cfg])
    (show (stride phase)*q+-373*((stride phase)*q) ≤ -372*((stride phase)*q) by linarith only [z])
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr cfg.one
  have eq : cost n (chargePins n f p) (-186*((stride phase)*q))^2 =
      chargePins n f p * cost n (chargePins n f p) (-372*((stride phase)*q)) := by
    rw [cost,cost,mul_pow,← rpow_mul_natCast hp.le,
      show (-186*((stride phase)*q))*(↑(2:ℕ)) = -372*((stride phase)*q) by push_cast;ring]
    ring
  rw [eq,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [e,b]) w

omit tiny in
lemma rate_budget : rate n k (stride phase) ≤ rate n k dampen / 4 := by
  have h : 4 ≤ (n:ℝ)^((stride phase)*q) := four cfg
  have a := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have y : 4*(n:ℝ)^(dampen*k) ≤ (n:ℝ)^((stride phase)*k) := by
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [←rpow_add a]
    apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
    unfold stride dampen
    linarith only [mul_le_mul_of_nonneg_left (show 4*(q:ℝ) ≤ k by exact_mod_cast cfg.lo) phase.lo,(phase.product q).1,show (4:ℝ)*q ≤ k by exact_mod_cast cfg.lo,Nat.cast_nonneg (α:=ℝ) q]
  have z := inv_anti₀ (by positivity) y
  rw [mul_inv_rev,←div_eq_mul_inv] at z
  exact z

end Diameter250.Split
