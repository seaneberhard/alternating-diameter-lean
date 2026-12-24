import Quantitative.Multiscale
import Reduction.Increase

/-!
# Parameters for the prefix lists

The gain needed from the suffix and the width of the prefix list
are accounted for separately.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

namespace Rates
variable {f : ℕ} {x y z w τ γ η σ δ : ℝ}

lemma sharp_ratio (hn : 1 ≤ n) (hd : d ≤ p) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f) :
    chargePins n f d ≤ cost n (chargePins n f p) ((501/1000:ℝ)*((p:ℝ)-d)) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have base : 1 ≤ (2*(f:ℝ)/n) * (n:ℝ)^(501/1000:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
    calc
      (n:ℝ) = (n:ℝ)^(499/1000:ℝ)*(n:ℝ)^(501/1000:ℝ) := by
        rw [← rpow_add hp];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) f]) (by positivity)
  have e := one_le_pow₀ (n:=p-d) base
  rw [mul_pow,← rpow_mul_natCast hp.le,Nat.cast_sub hd] at e
  have b := le_mul_of_one_le_right (chargePins_nn n f d) e
  unfold cost chargePins at *
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le hd] at b

lemma sharp_drop (hn : 1 ≤ n) (hd : d ≤ p) (hf : (n:ℝ)^(499/1000:ℝ) ≤ f)
    (h : (501/1000:ℝ)*((p:ℝ)-d) + z ≤ x) :
    chargePins n f d * (n:ℝ)^z ≤ cost n (chargePins n f p) x := by
  rw [mul_comm]
  exact pay hn (chargePins_nn _ _ _) (le_refl _) (by linarith only [h])
    (by positivity) (sharp_ratio hn hd hf)


/-- With a wide level range the pattern count and the prediction list
must be charged separately. Each still fits within the covariance saving. -/
def widthRate (η : ℝ) := 29*η

def listRate (η : ℝ) := 59*η

structure WideSetup (n k q : ℕ) (η : ℝ) : Prop where
  hk : k+2 ≤ n
  large : 2*k ≤ n
  pos : 1 ≤ k
  bottom : 32768 ≤ k
  lo : 4*q ≤ k
  hi : k ≤ 4*q+3
  ep : 0 < η
  room : 8*(k:ℝ) ≤ (n:ℝ)^(180*η)
  high : (1024:ℝ)^6 ≤ (n:ℝ)^η
  enough : 300 + log (n:ℝ) ≤ (n:ℝ)^(η/10)
  divisors : ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ η/10*(j:ℝ)
  base : 100*η ≤ 1/10

variable (cfg : WideSetup n k q η) {P : Tuples n p}

include cfg

lemma WideSetup.one : 1 ≤ n := by linarith [cfg.hk]

lemma WideSetup.base_size : 8 ≤ 8*(k:ℝ) := by
  linarith only [show (1:ℝ) ≤ k from Nat.one_le_cast.mpr cfg.pos]

lemma WideSetup.excess (pk : p ≤ k) : 512*1024^p ≤ (n:ℝ)^(η*q) := by
  have b := cfg.high
  have pq : p+1 ≤ 6*q := by have := cfg.hi; have := cfg.bottom; omega
  have y : ((n:ℝ)^η)^q ≤ (n:ℝ)^(η*q) := (rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm.le
  apply le_trans _ ((pow_le_pow_left₀ (by norm_num) b _).trans y)
  rw [← pow_mul]
  exact le_trans (by rw [pow_succ']; gcongr; norm_num : 512*(1024:ℝ)^p ≤ 1024^(p+1))
    (pow_le_pow_right₀ (by norm_num) pq)

lemma wide_layer_price (pk : p ≤ k) (f : ℕ) {s l : ℝ}
    (hs : s ≤ (n:ℝ)^(-40*(η*q))) (hl : l ≤ (n:ℝ)^(178*(η*q))) :
    s * (2*chargePins n f p) + l*cost n (chargePins n f p) (-196*(η*q)) ≤
      cost n (chargePins n f p) (-(η*q)) * rate n k η := by
  have hn : 1 ≤ n := cfg.one
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have high : 2 ≤ (n:ℝ)^(η*q) := by
    have b := cfg.excess pk
    linarith only [b,one_le_pow₀ (show (1:ℝ) ≤ 1024 by norm_num) (n:=p)]
  have w := chargePins_nn n f p
  have e := shift hn w high (show η*q+-40*(η*q) ≤ -8*(η*q) by linarith only [mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have y := shift hn w hl (show 178*(η*q)+-196*(η*q) ≤ -8*(η*q) by linarith only [mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have z := shift hn w high (show η*q+-8*(η*q) ≤ -(η*q) + -(η*k) by
    have t : (k:ℝ) ≤ 5*q := by exact_mod_cast (show k ≤ 5*q by have := cfg.hi; have := cfg.bottom; omega)
    linarith only [mul_le_mul_of_nonneg_left t cfg.ep.le,
      mul_nonneg cfg.ep.le (Nat.cast_nonneg (α:=ℝ) q)])
  have first : s * (2*chargePins n f p) ≤ cost n (chargePins n f p) (-8*(η*q)) := by
    refine le_trans ?_ e
    rw [mul_comm s,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs w) (by norm_num)
  have b := (add_le_add first y).trans (show _ ≤ cost n _ _ by
    rw [← two_mul];exact z)
  refine b.trans_eq ?_
  rw [cost,cost,rate,Real.rpow_add hp,← mul_assoc,Real.rpow_neg hp.le (η*k)]

end Rates

end Babai.Alt
