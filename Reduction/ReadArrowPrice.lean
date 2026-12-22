import Reduction.ReadArrows
import Reduction.Harmonic

/-! Section 10. Numerical estimates for sequential exposure of 2q arrows.
We keep the actual denominator for sampling outside a prescribed prefix. -/
noncomputable section
open Finset Real
namespace Babai.Alt.Reading
variable {n k p h q : ℕ}

/-- Cost of the 2q exposures after the factorial estimate. -/
theorem arrow_price (hn : 1 ≤ n) (hk : 25 ≤ k) (hq : q = k/25)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) :
    2 * (4*(q:ℝ))^(4*q) * (8*(q:ℝ)+2)^(2*q) * (n:ℝ)^(-(1/100:ℝ)*q) ≤
      (n:ℝ)^(-(9/1000:ℝ)*q) := by
  let R := (n:ℝ)^(1/1000000:ℝ)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 ≤ R := by unfold R; positivity
  have a : 2 ≤ R := le_trans (by exact_mod_cast (by omega : 2 ≤ k)) small
  have b : 4*(q:ℝ) ≤ R := le_trans (by exact_mod_cast (by omega : 4*q ≤ k)) small
  have c : 8*(q:ℝ)+2 ≤ R := le_trans (by exact_mod_cast (by omega : 8*q+2 ≤ k)) small
  calc
    _ ≤ R * R^(4*q) * R^(2*q) * (n:ℝ)^(-(1/100:ℝ)*q) := by gcongr
    _ = R^(1+4*q+2*q) * (n:ℝ)^(-(1/100:ℝ)*q) := by rw [pow_add,pow_add,pow_one]
    _ ≤ _ := by
      unfold R
      rw [← rpow_mul_natCast np.le,← rpow_add np]
      apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
      push_cast
      linarith only [show 1 ≤ (q:ℝ) by exact_mod_cast (by omega : 1 ≤ q)]

/-- Even with p letters already prescribed, losing half of n^h is sufficient.
The same bound applies with p = 0 at the original tuple level. -/
theorem arrow_slots (hn : 1 ≤ n) (hk : 25 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (hp : p ≤ k) (hh : h ≤ k) :
    (n:ℝ)^h / 2 ≤ slots (n-p) h := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have kr : 25 ≤ (k:ℝ) := by exact_mod_cast hk
  have cube : (k:ℝ)^3 ≤ n := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) small 3).trans ?_
    rw [← rpow_mul_natCast np.le]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  have width : 2*(k:ℝ) ≤ n := by
    nlinarith only [kr,cube,mul_nonneg (show 0 ≤ (k:ℝ)-4 by linarith only [kr])
      (sq_nonneg (k:ℝ)),sq_nonneg ((k:ℝ)-1)]
  have keep : 4*(h:ℝ)*k ≤ n := by
    have hr : (h:ℝ) ≤ k := Nat.cast_le.mpr hh
    nlinarith only [cube,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) k),
      mul_nonneg (show 0 ≤ (k:ℝ)-4 by linarith only [kr]) (sq_nonneg (k:ℝ))]
  let x := ((n:ℝ)-2*k)/n
  have xpos : 0 ≤ x := div_nonneg (sub_nonneg.mpr width) np.le
  have loss : (h:ℝ)*(1-x) ≤ 1/2 := by
    have eq : 1-x = 2*(k:ℝ)/n := by unfold x; field_simp; ring
    rw [eq,← mul_div_assoc,div_le_iff₀ np]
    linarith only [keep]
  have bern := one_add_mul_le_pow (show -2 ≤ x-1 by linarith only [xpos]) h
  rw [add_sub_cancel] at bern
  have half : (1:ℝ)/2 ≤ x^h := by linarith only [bern,loss]
  unfold x at half
  rw [div_pow,le_div_iff₀ (by positivity),one_div,inv_mul_eq_div] at half
  have low : (n:ℝ)-2*k ≤ ((n-p+1-h:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ (n-p+1-h)+2*k by omega)
  refine half.trans ((pow_le_pow_left₀ (sub_nonneg.mpr width) low h).trans ?_)
  unfold slots
  exact_mod_cast Nat.pow_sub_le_descFactorial (n-p) h

/-- The price of a list (z,Tz,z',Tz') containing h distinct letters. -/
theorem arrow_factor (hn : 1 ≤ n) (hk : 25 ≤ k) (hq : q = k/25)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (hp : p ≤ k)
    (lo : q ≤ h) (hi : h ≤ 4*q) :
    (h.factorial:ℝ) / slots (n-p) h ≤
      2 * (4*(q:ℝ))^(4*q) * (n:ℝ)^(-(1/100:ℝ)*q) * (n:ℝ)^(-(99/100:ℝ)*h) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have fact : (h.factorial:ℝ) ≤ (4*(q:ℝ))^(4*q) := by
    exact_mod_cast ((Nat.factorial_le hi).trans (Nat.factorial_le_pow _))
  have den := arrow_slots hn hk small hp (show h ≤ k by omega)
  calc
    _ ≤ (h.factorial:ℝ) / ((n:ℝ)^h / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) den
    _ ≤ (4*(q:ℝ))^(4*q) / ((n:ℝ)^h / 2) := div_le_div_of_nonneg_right fact (by positivity)
    _ = 2 * (4*(q:ℝ))^(4*q) * (n:ℝ)^(-(h:ℝ)) := by
      rw [Real.rpow_neg np.le,Real.rpow_natCast,div_div_eq_mul_div]
      ring
    _ ≤ _ := by
      rw [mul_assoc (2 * (4*(q:ℝ))^(4*q)),← rpow_add np]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
          (by linarith only [show (q:ℝ) ≤ h from Nat.cast_le.mpr lo])) (by positivity)

/-- Section 10, the complete numerical bound off the diagonal.
Summing absolute values of *conditional means* suffices after cancellation. -/
theorem arrow_off_diagonal (hn : 1 ≤ n) (hk : 25 ≤ k) (hq : q = k/25)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (hp : p ≤ k)
    (T : Equiv.Perm (Fin n))
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      let h := (arrowLabels T z ∪ arrowLabels T z').card
      (h.factorial:ℝ) / slots (n-p) h) ≤ (n:ℝ)^(-(9/1000:ℝ)*q) := by
  have pair (z z' : Tuples n q) :=
    arrow_factor hn hk hq small hp (arrow_pair_card T z z').1 (arrow_pair_card T z z').2
  refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => pair z z').trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weighted_arrows T q hn hfix) (by positivity)).trans ?_
  rw [mul_right_comm]
  exact arrow_price hn hk hq small

/-- The constants in the weighted Cauchy--Schwarz step of §10.
The diagonal term is averaged through the reciprocal fibre size. -/
theorem arrow_transfer_price {E : ℝ} (hn : 1 ≤ n) (hk : 200 ≤ k) (hq : q = k/25)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (vol : log (slots n k) ≤ E) :
    √(4 * (4 * (exp (-E/2) + (n:ℝ)^(-(9/1000:ℝ)*q)) +
      (n:ℝ)^((q:ℝ) - (125/1000:ℝ)*k))) ≤ (n:ℝ)^(-(3/1000:ℝ)*q) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have kr : 200 ≤ (k:ℝ) := by exact_mod_cast hk
  have qr : 1 ≤ (q:ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have qk : 25*(q:ℝ) ≤ k := by exact_mod_cast (by omega : 25*q ≤ k)
  have big := small.trans (Real.rpow_le_self_of_one_le one (by norm_num))
  have count : (n:ℝ)^q ≤ slots n k := by
    calc
      _ ≤ (n:ℝ)^(q+1)/2 := by
        rw [pow_succ, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (by linarith only [kr,big]) (by positivity)
      _ ≤ (n:ℝ)^k/2 :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ one (by omega)) (by norm_num)
      _ ≤ _ := by
        simpa only [Nat.sub_zero] using arrow_slots hn (show 25 ≤ k by omega) small
          (Nat.zero_le k) (le_refl k)
  have diagonal : exp (-E/2) ≤ (n:ℝ)^(-(9/1000:ℝ)*q) := by
    have a := (log_le_log (by positivity) count).trans vol
    rw [Real.log_pow] at a
    rw [Real.rpow_def_of_pos np, Real.exp_le_exp]
    linarith only [a, mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (log_nonneg one)]
  have transfer : (n:ℝ)^((q:ℝ) - (125/1000:ℝ)*k) ≤ (n:ℝ)^(-(9/1000:ℝ)*q) :=
    rpow_le_rpow_of_exponent_le one (by linarith only [qr,qk])
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 36 * (n:ℝ)^(-(9/1000:ℝ)*q) := by linarith only [diagonal,transfer]
    _ ≤ (n:ℝ)^(1/1000000:ℝ) * (n:ℝ)^(-(9/1000:ℝ)*q) :=
      mul_le_mul_of_nonneg_right (by linarith only [small,kr]) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add np,← rpow_mul_natCast np.le]
      apply rpow_le_rpow_of_exponent_le one
      push_cast
      linarith only [qr]

end Babai.Alt.Reading
end
