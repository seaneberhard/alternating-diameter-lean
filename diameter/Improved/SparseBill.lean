import Improved.Scales

/-!
# The cost of recording the exact prefix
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

include cfg tiny

lemma small_constants : 80 ≤ (n:ℝ)^(3*(tick*q)) := by
  have h := length_pos cfg
  refine le_trans (by norm_num : (80:ℝ) ≤ 8^3) ?_
  apply (pow_le_pow_left₀ (by norm_num) (cfg.base_size.trans tiny) 3).trans
  have nn := Nat.cast_nonneg (α:=ℝ) n
  rw [←rpow_mul_natCast nn]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  unfold tick
  push_cast
  linarith only [Nat.one_le_cast (α:=ℝ) |>.mpr h]

lemma pins_price (pk : p ≤ k) (dp : d ≤ p) :
    chargePins n p d ≤ (n:ℝ)^((5*(tick*q))-d) := by
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have t := five cfg
  have u : 2*(p:ℝ) ≤ (n:ℝ)^tick := (show 2*(p:ℝ) ≤ 8*k by
    exact_mod_cast (by omega : 2*p ≤ 8*k)).trans tiny
  rw [chargePins,div_pow,Real.rpow_sub pos,Real.rpow_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity) u d).trans
  rw [←rpow_mul_natCast pos.le]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr cfg.one)
  unfold tick
  linarith only [show (d:ℝ) ≤ 5*q by exact_mod_cast (by omega : d ≤ 5*q)]

lemma single_bill (pk : p ≤ k) (top : (p:ℝ)+q ≤ k+(advance phase)*q) :
    ((n:ℝ)^k)⁻¹*(2*chargePins n p p) +
      spikeLoss n p p (min p (k-q)) (splitAt n q (thinCut phase))
        (threshold n q (thinLimit phase)) (decay n q (thinDecay phase)) ≤ singleProb n p * (rate n k dampen/4) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr cfg.one
  have hn := Nat.one_le_cast (α:=ℝ) |>.mpr cfg.one
  have q0 := Nat.cast_nonneg (α:=ℝ) q
  have h := cfg.lo
  let d := min p (k-q)
  let z := -(p:ℝ)-8*(tick*q)
  have fee := pins_price cfg tiny pk le_rfl
  have kq : (q:ℝ) ≤ k := by exact_mod_cast (by omega : q ≤ k)
  have t : (p:ℝ)-d ≤ (advance phase)*q := by
    dsimp [d]
    rw [Nat.cast_min,Nat.cast_sub (by omega : q ≤ k)]
    rcases le_total (p:ℝ) (k-q:ℝ) with g|g
    · rw [min_eq_left g,sub_self];unfold advance; linarith only [(phase.product q).2,Nat.cast_nonneg (α:=ℝ) q]
    rw [min_eq_right g];linarith only [top]
  have a : ((n:ℝ)^k)⁻¹*chargePins n p p ≤ (n:ℝ)^z := by
    apply (mul_le_mul_of_nonneg_left fee (by positivity : 0 ≤ ((n:ℝ)^k)⁻¹)).trans
    rw [←rpow_natCast,←rpow_neg hp.le,←rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    unfold z tick
    linarith only [q0,kq]
  have b : chargePins n p p * (splitAt n q (thinCut phase) *
      (threshold n q (thinLimit phase) * splitAt n q (thinCut phase))) ≤ (n:ℝ)^z := by
    unfold splitAt threshold
    refine (mul_le_mul_of_nonneg_right fee (by positivity)).trans ?_
    rw [←rpow_add hp,←rpow_add hp,←rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    unfold z tick thinCut thinLimit
    linarith only [q0]
  have c : chargePins n p d * decay n q (thinDecay phase) ≤ (n:ℝ)^z := by
    refine (mul_le_mul_of_nonneg_right (pins_price cfg tiny pk (min_le_left p (k-q)))
      (decay_nn _ _ _)).trans ?_
    unfold decay
    rw [←rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    unfold z tick thinDecay
    unfold advance at t
    unfold d at t
    linarith only [t]
  have u : 80*(n:ℝ)^z ≤ ((n:ℝ)^p)⁻¹ * ((n:ℝ)^(dampen*k))⁻¹ := by
    refine (mul_le_mul_of_nonneg_right (small_constants cfg tiny) (by positivity)).trans ?_
    rw [←rpow_add hp,←rpow_natCast,←rpow_neg hp.le,←rpow_neg hp.le,←rpow_add hp]
    apply rpow_le_rpow_of_exponent_le hn
    unfold z tick dampen
    linarith only [show (k:ℝ) ≤ 5*q by exact_mod_cast five cfg]
  unfold spikeLoss singleProb rate
  unfold d at c
  linarith only [a,b,c,u]

end Diameter250.Split
