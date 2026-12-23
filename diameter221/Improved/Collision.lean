import Improved.Middle

/-!
# Turning small excess collision mass back into a relative tuple law

Repeated squaring squares the excess. This follows directly from the
nonnegative level traces. We keep the law on a word ball throughout.
-/
noncomputable section
open Real Filter Babai.Alt GroupDiameter
namespace Diameter250.Shuffle
variable {n t b h k m s j v : ℕ}
open Equiv Finset Vtlean.NonVN
variable {S : Finset (A n)} {r : ℝ} {μ : Law (Perm (Fin n))}

lemma square_error (ht : 2*t ≤ n) :
    collisions t (μ*μ) - 1 ≤ (collisions t μ - 1)^2 := by
  obtain ⟨ξ,hξ,cap⟩ := collisions_mul_le_fixedTuples_sq t μ μ
  have e : ξ = μ := by simpa using hξ
  subst ξ
  rw [collisions_eq_fixedTuples (μ:=μ),fixedTuples_eq_sum_levels ht,add_sub_cancel_left]
  rw [fixedTuples_eq_sum_levels ht] at cap
  have pd := positiveDefinite_symmetrize μ
  apply (sub_le_iff_le_add'.mpr cap).trans
  apply le_trans _ (sum_sq_le_sq_sum_of_nonneg
    (fun i _ => mul_nonneg (Nat.cast_nonneg (t.choose i)) (pd.levelTrace_nonneg i)))
  refine sum_le_sum fun i _ => ?_
  rw [mul_pow]
  exact mul_le_mul (by exact_mod_cast Nat.le_self_pow two_ne_zero _) (pd.levelTrace_sq_le i)
    ((pd.pow 2).levelTrace_nonneg i) (sq_nonneg _)

def twice (hr : 0 ≤ r) (ν : Babai.Law (ball S r)) : Babai.Law (ball S (r+r)) :=
  ν.product ν (fun _ hx _ hy => mem_ball_mul hr hr hx hy)

lemma lift_twice (hr : 0 ≤ r) (ν : Babai.Law (ball S r)) :
    liftLaw (twice hr ν) = liftLaw ν * liftLaw ν := rfl

lemma iterate_error (ht : 2*t ≤ n) (hr : 0 ≤ r) (ν : Babai.Law (ball S r))
    (small : collisions t (liftLaw ν) ≤ 1+1/2) (k : ℕ) :
    ∃ ξ : Babai.Law (ball S ((2:ℝ)^k*r)),
      collisions t (liftLaw ξ) - 1 ≤ (1/2:ℝ)^(2^k:ℕ) := by
  induction k with
  | zero => rw [pow_zero,one_mul,pow_zero,pow_one]; exact ⟨ν,by linarith only [small]⟩
  | succ k ih =>
    obtain ⟨ξ,hξ⟩ := ih
    have p : 0 ≤ (2:ℝ)^k*r := by positivity
    rw [pow_succ',mul_assoc,two_mul,pow_succ,pow_mul]
    refine ⟨twice p ξ,?_⟩
    rw [lift_twice]
    apply (square_error ht).trans
    apply pow_le_pow_left₀ _ hξ
    rw [collisions_eq_fixedTuples,fixedTuples_eq_sum_levels ht,add_sub_cancel_left]
    exact sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _)
      ((positiveDefinite_symmetrize (liftLaw ξ)).levelTrace_nonneg i))

lemma entry_error (ht : t ≤ n) (μ : Law (Perm (Fin n))) (x y : Tuple n t) :
    ((μ.pr (fun g => g • x = y)) - (Fintype.card (Tuple n t):ℝ)⁻¹)^2 ≤
      collisions t μ - 1 := by
  classical
  let N := (Fintype.card (Tuple n t):ℝ)
  let p (x y : Tuple n t) := μ.pr fun g => g • x = y
  have row (x : Tuple n t) : ∑ y, p x y = 1 := (μ.map (fun g => g • x)).sum_pr
  have : Nonempty (Tuple n t) := ⟨Fin.castLEEmb ht⟩
  have np : 0 < N := by unfold N;positivity
  have norm (x : Tuple n t) : (∑ y, (p x y - N⁻¹)^2) = (∑ y, (p x y)^2) - N⁻¹ := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,row,
      sum_const,card_univ,nsmul_eq_mul]
    change _ - 2*1*N⁻¹ + N*(N⁻¹)^2 = _
    field_simp
    ring
  apply le_trans (b := ∑ a, ∑ b, (p a b - N⁻¹)^2)
  · exact (single_le_sum (f:=fun b => (p x b - N⁻¹)^2) (fun _ _ => sq_nonneg _)
      (mem_univ y)).trans (single_le_sum (f:=fun a => ∑ b, (p a b - N⁻¹)^2)
        (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ x))
  simp only [norm,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  change collisions t μ - N*N⁻¹ ≤ _
  rw [mul_inv_cancel₀ np.ne']

theorem relative (ht : t ≤ n) (np : 0 < (n:ℝ)) (ν : Babai.Law (ball S r))
    (quality : collisions t (liftLaw ν) - 1 ≤ ((n:ℝ)^(22*t))⁻¹) :
    ν.Mixes (Tuples n t) (precision n t) := by
  have hn : 0 < (n.descFactorial t:ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr ht)
  apply Babai.Law.mixes_iff.mpr
  intro x y
  have a := (entry_error ht (liftLaw ν) x y).trans quality
  rw [Law.pr_eq] at a
  apply le_of_sq_le_sq _ (by unfold precision;positivity)
  rw [sq_abs]
  apply a.trans
  change ((n:ℝ)^(22*t))⁻¹ ≤ (precision n t * (Fintype.card (Tuples n t):ℝ)⁻¹)^2
  rw [tuple_card,precision,← mul_inv,inv_pow]
  apply inv_anti₀ (by positivity)
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.descFactorial_le_pow n t : (n.descFactorial t:ℝ) ≤ (n:ℝ)^t)
      (by positivity : 0 ≤ (n:ℝ)^(10*t))) 2).trans
  rw [←pow_add,←pow_mul,show (10*t+t)*2 = 22*t by omega]

lemma repeats (hn : Room n) {v : ℕ} (lo : 1 ≤ v) (cap : (v:ℝ) ≤ log (n:ℝ)^5) :
    ∃ k : ℕ, (2:ℝ)^k ≤ (n:ℝ)^(1/100:ℝ) ∧
      (1/2:ℝ)^(2^k:ℕ) ≤ ((n:ℝ)^(22*v))⁻¹ := by
  have np := hn.pos
  have lp := hn.plus
  have vp : (1:ℝ) ≤ v := Nat.one_le_cast.mpr lo
  have floor : 1 ≤ 44*(v:ℝ)*log (n:ℝ) := by
    linarith only [hn.L,mul_le_mul_of_nonneg_right vp lp.le]
  obtain ⟨i,l,u⟩ := exists_nat_pow_near floor (by norm_num : (1:ℝ)<2)
  refine ⟨i+1,?_,?_⟩
  · apply le_trans _ (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
    rw [pow_succ]
    have c : 88 ≤ log (n:ℝ)^4 :=
      (by linarith only [hn.L] : 88 ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.L]) (by decide))
    linarith only [mul_le_mul_of_nonneg_right cap lp.le,l,
      mul_le_mul_of_nonneg_right c (show 0 ≤ log (n:ℝ)^6 by positivity)]
  rw [one_div,inv_pow,inv_le_inv₀ (by positivity) (by positivity),
    ← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith only [u,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (show (0:ℝ) ≤ 2^(i+1) by positivity), pow_pos (by norm_num : (0:ℝ)<2) (i+1)]

theorem amplify (hn : Room n) (ht : 2*t ≤ n) (lo : 2 ≤ t)
    (cap : (t:ℝ) ≤ log (n:ℝ)^5) (hr : 0 ≤ r) (ν : Babai.Law (ball S r))
    (quality : collisions t (liftLaw ν) ≤ 1+1/2) :
    Level S ((n:ℝ)^(1/100:ℝ)*r) t := by
  obtain ⟨k,price,small⟩ := repeats hn (by omega) cap
  obtain ⟨ξ,hξ⟩ := iterate_error ht hr ν quality k
  apply Level.radius _ (mul_le_mul_of_nonneg_right price hr)
  exact ⟨by omega,ξ,relative (by omega) hn.pos ξ (hξ.trans small)⟩

end Diameter250.Shuffle
