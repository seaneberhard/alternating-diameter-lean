import Reduction.ReadArrowPair

/-!
# The off-diagonal term of the fourth moment in §6

We use the cancellation and sequential exposure lemmas of the reading
draft. Keeping the actual number of distinct labels in the factorial
bound gives the saving needed for the longer suffix.
-/

open Finset Real
namespace Babai.Alt.Reading.Arrow

variable {n k p h q : ℕ} {C : Finset (A n)} {ν : Law C} {u : Tuples n q → ℝ}

/-- Even with p letters already prescribed, losing half of n^h is sufficient.
The same bound applies with p = 0 at the original tuple level. -/
theorem arrow_slots13 (hn : 1 ≤ n) (hk : 25 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hp : p ≤ k) (hh : h ≤ k) :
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

private theorem weighted_arrows13 (T : Equiv.Perm (Fin n)) (q : ℕ) (hn : 1 ≤ n)
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      (n:ℝ)^(-(804/1000:ℝ)*((arrowLabels T z ∪ arrowLabels T z').card:ℝ))) ≤
      (8*(q:ℝ)+2)^(2*q) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  simp_rw [rpow_mul_natCast np.le]
  refine arrows T q (by positivity) ?_ ?_ ?_
  · exact (rpow_le_rpow_of_exponent_le one (by norm_num : -(804/1000:ℝ) ≤ 0)).trans_eq
      (rpow_zero _)
  · refine (mul_le_mul_of_nonneg_left hfix (by positivity)).trans ?_
    rw [← rpow_add np,neg_add_cancel,rpow_zero]
  · rw [sq,← rpow_add np]
    calc
      _ = (n:ℝ)^(-(804/1000:ℝ) + -(804/1000:ℝ) + 1) := by
        rw [rpow_add np _ (1:ℝ),rpow_one]
      _ ≤ (n:ℝ)^(0:ℝ) := rpow_le_rpow_of_exponent_le one (by norm_num)
      _ = 1 := rpow_zero _

/-- If there are h distinct letters, the factorial costs at most n^(2h/1000). -/
private theorem factor13 (hn : 1 ≤ n) (hk : 10000 ≤ k)
    (hq : q = (146*k + 999)/1000) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hp : p ≤ k)
    (lo : q ≤ h) (hi : h ≤ 4*q) :
    (h.factorial:ℝ) / slots (n-p) h ≤
      2 * (n:ℝ)^(-(194/1000:ℝ)*q) * (n:ℝ)^(-(804/1000:ℝ)*h) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hh : h ≤ k := by omega
  have fact : (h.factorial:ℝ) ≤ ((n:ℝ)^(2/1000:ℝ))^h := by
    have base : (h.factorial:ℝ) ≤ (h:ℝ)^h := by exact_mod_cast Nat.factorial_le_pow h
    exact base.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr hh).trans small) h)
  have den := arrow_slots13 hn (by omega : 25 ≤ k) small hp hh
  calc
    _ ≤ (h.factorial:ℝ) / ((n:ℝ)^h / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) den
    _ ≤ ((n:ℝ)^(2/1000:ℝ))^h / ((n:ℝ)^h / 2) :=
      div_le_div_of_nonneg_right fact (by positivity)
    _ = 2 * ((n:ℝ)^(2/1000:ℝ))^h * (n:ℝ)^(-(h:ℝ)) := by
      rw [Real.rpow_neg np.le,Real.rpow_natCast,div_div_eq_mul_div]
      ring
    _ ≤ _ := by
      rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),← rpow_mul_natCast np.le,
        ← rpow_add np,← rpow_add np]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
          (by linarith only [show (q:ℝ) ≤ h from Nat.cast_le.mpr lo])) (by norm_num)

/-- The 2q exposures cost at most n^(44q/10000). -/
private theorem off_diagonal13 (hn : 1 ≤ n) (hk : 10000 ≤ k)
    (hq : q = (146*k + 999)/1000) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) (hp : p ≤ k)
    (T : Equiv.Perm (Fin n))
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      let h := (arrowLabels T z ∪ arrowLabels T z').card
      (h.factorial:ℝ) / slots (n-p) h) ≤ 2 * (n:ℝ)^(-(1896/10000:ℝ)*q) := by
  have point (z z' : Tuples n q) :=
    factor13 hn hk hq small hp (arrow_pair_card T z z').1 (arrow_pair_card T z z').2
  refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => point z z').trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weighted_arrows13 T q hn hfix) (by positivity)).trans ?_
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have two : 2 ≤ (n:ℝ)^(22/10000-2/1000:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by positivity)
    rw [← rpow_mul_natCast np.le, show ((22/10000-2/1000:ℝ)*(↑(10:ℕ):ℝ)) = 2/1000 by norm_num]
    exact le_trans (by norm_num; exact_mod_cast (by omega : 1024 ≤ k)) small
  have bound : 8*(q:ℝ)+2 ≤ (n:ℝ)^(22/10000:ℝ) := by
    refine (le_trans (by exact_mod_cast (by omega : 8*q+2 ≤ 2*k) : 8*(q:ℝ)+2 ≤ 2*k)
      (mul_le_mul two small (by positivity) (by positivity))).trans_eq ?_
    rw [← rpow_add np, sub_add_cancel]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bound (2*q))
    (by positivity)).trans_eq ?_
  rw [mul_assoc (2:ℝ),← rpow_mul_natCast np.le,← rpow_add np]
  apply congrArg (fun t : ℝ => 2 * (n:ℝ)^t)
  push_cast
  ring

/-- The conditional off-diagonal estimate, multiplied by the probability
of the prefix prescription. -/
theorem pair13 (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (hk : 10000 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hp : p ≤ k) (hq : q = (146*k + 999)/1000) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n))
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) ≤
    ν.prob (fun v => v • R = P) * (2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) := by
  let g (z : Tuples n q) (v : A n) := u (v • z) * u (v • (T • z))
  let f (z z' : Tuples n q) (v : A n) := bit (v • R = P) * (g z v * g z' v)
  have expand (v : A n) :
      bit (v • R = P) * (∑ z, g z v)^2 = ∑ z, ∑ z', f z z' v := by
    rw [sq, sum_mul]
    simp only [f, mul_sum]
  have room : p+4*q ≤ 2*k := by omega
  change ν.mean (fun v => bit (v • R = P) * (∑ z, g z v)^2) ≤ _
  simp_rw [expand]
  rw [ν.linear_sum univ (fun z v => ∑ z', f z z' v)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (off_diagonal13 (by omega : 1 ≤ n) hk hq small hp T hfix)
    (ν.prob_nonneg (fun v => v • R = P)))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [ν.linear_sum univ (f z), mul_sum]
  exact sum_le_sum fun z' _ => (le_abs_self _).trans
    (factorial_bound exacts big room P R hu norm off T z z')

end Babai.Alt.Reading.Arrow
