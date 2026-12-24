import Improved.Collision
import Improved.Fare

/-!
# Reaching every tuple after repeated squaring

The information cost for a prescribed tuple of polylogarithmic length
is itself polylogarithmic. Thus the distance estimate costs a little
more than the square root of the number of factors.
-/
noncomputable section
open Real Finset Equiv Vtlean.NonVN GroupDiameter Babai.Alt
namespace Diameter250.Shuffle
variable {n t k m : ℕ} {S : Finset (A n)} {r b c : ℝ} {μ : Law (Perm (Fin n))}

lemma repeat_power (ht : 2*t ≤ n) (small : collisions t μ ≤ 1+1/2) (k : ℕ) :
    collisions t (μ^(2^k:ℕ)) - 1 ≤ (1/2:ℝ)^(2^k:ℕ) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_one,pow_one]
    linarith only [small]
  | succ k ih =>
    rw [pow_succ,pow_mul,pow_mul,sq (μ ^ _)]
    apply (square_error ht).trans
    apply pow_le_pow_left₀ _ ih
    rw [collisions_eq_fixedTuples,fixedTuples_eq_sum_levels ht,add_sub_cancel_left]
    exact sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _)
      ((positiveDefinite_symmetrize _).levelTrace_nonneg i))

lemma probability (hn : Room n) (ht : t ≤ n) (lo : 1 ≤ t)
    (small : collisions t μ - 1 ≤ ((n:ℝ)^(22*t))⁻¹) (x y : Tuple n t) :
    exp (-(↑(2*t:ℕ)*log (n:ℝ))) ≤ μ.pr (fun g => g • x = y) := by
  have p := hn.pos
  have h := (entry_error ht μ x y).trans small
  let N := (Fintype.card (Tuple n t):ℝ)
  have np : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have a : N ≤ (n:ℝ)^t := by
    change (Fintype.card (Tuples n t):ℝ) ≤ _
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n t
  have v : (2:ℝ) ≤ (n:ℝ)^t := (by exact_mod_cast (show 2 ≤ n by have := hn.size;omega) :
     (2:ℝ) ≤ n).trans (le_self_pow₀ hn.one.le (by omega))
  have u : 2*((n:ℝ)^(2*t))⁻¹ ≤ N⁻¹ := by
    rw [←div_eq_mul_inv,←one_div N,div_le_div_iff₀ (by positivity) np,one_mul,
      mul_comm 2 t,pow_mul,sq]
    exact mul_le_mul v a np.le (by positivity)
  have q : ((n:ℝ)^(22*t))⁻¹ ≤ (((n:ℝ)^(2*t))⁻¹)^2 := by
    rw [inv_pow,←pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hn.one.le (by omega))
  have e : |μ.pr (fun g => g • x = y)-N⁻¹| ≤ ((n:ℝ)^(2*t))⁻¹ :=
    le_of_sq_le_sq (by rw [sq_abs]; exact h.trans q) (by positivity)
  have w := (abs_le.mp e).1
  rw [exp_neg,←log_pow,exp_log (by positivity)]
  change -((n:ℝ)^(2*t))⁻¹ ≤ μ.pr (fun g => g • x = y) - N⁻¹ at w
  linarith only [w,u]

lemma tuple_entropy (hn : Room n) (top : (t:ℝ) ≤ log (n:ℝ)^5) :
    ↑(2*t:ℕ)*log (n:ℝ) ≤ (n:ℝ)^(1/100:ℝ) := by
  have l := hn.plus
  have a : 2 ≤ log (n:ℝ)^4 := (by linarith only [hn.L] : 2 ≤ log (n:ℝ)).trans
    (le_self_pow₀ (by linarith only [hn.L]) (by decide))
  apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  push_cast
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ log (n:ℝ)^6 by positivity),
    mul_le_mul_of_nonneg_right top l.le]

theorem short_cross (hn : Room n) (hr : 0 ≤ r)
    (hl : ∀ g ∈ μ.support, ∃ v ∈ ball S r, v.val = g)
    (ht : 2*t ≤ n) (lo : 2 ≤ t) (top : (t:ℝ) ≤ log (n:ℝ)^5)
    (quality : collisions t (symmetrize μ ^ m) ≤ 1+1/2)
    (bill : (n:ℝ)^(1/100:ℝ)*m ≤ (n:ℝ)^b)
    (ab : 1/100 ≤ b) (price : (1/100+b)/2+1/100 ≤ c) :
    Babai.Reaches (ball S ((n:ℝ)^c*r)) (Tuples n t) := by
  obtain ⟨k,cost,s⟩ := repeats hn (by omega) top
  have a := (repeat_power ht quality k).trans s
  rw [←pow_mul] at a
  have bnd : ((m * 2^k:ℕ):ℝ) ≤ (n:ℝ)^b := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    exact (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)).trans bill
  intro x g
  exact Walk.reach hn hr hl (probability hn (by omega) (by omega) a x (g • x))
    bnd (tuple_entropy hn top) ab price

end Diameter250.Shuffle
