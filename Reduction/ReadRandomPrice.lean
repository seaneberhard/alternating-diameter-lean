import Reduction.FourthCount

/-! §10. Pay the diagonal of the kernel by averaging the reciprocal size
of the actual fibre. The two-copy transfer error is independent of the fibre. -/
noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading

/-- The original tuple law pays for the greatest exponent in a diagonal term. -/
theorem reciprocal_price {n k q : ℕ} {S : Finset (A n)} {r : ℝ}
    (hn : 1 ≤ n) (hq : q = k/25) (lev : Level S r k) :
    (n:ℝ)^(2*q) ≤ exp (volume S r / 2) := by
  let h := 2*q
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have room := lev.1
  have low := lev.restrict (show 4*h ≤ k by unfold h; omega)
  have bound : ((n:ℝ)/2)^(4*h) ≤ ((ball S r).card:ℝ) :=
    (slots_pow (by unfold h; omega : 2*(4*h) ≤ n)).trans (Nat.cast_le.mpr low.card)
  have vol : 2*((h:ℝ)*log (n:ℝ)) ≤ volume S r := by
    have a := log_le_log (by positivity) bound
    rw [log_pow, log_div pos.ne' (by norm_num)] at a
    change _ ≤ volume S r at a
    have b := low.size
    push_cast at a b
    linarith only [a, b, mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α:=ℝ) h)]
  change (n:ℝ)^h ≤ _
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_pow, log_exp]
  linarith only [vol]

/-- Two copies of the Haar bound suffice for the random fibre, and we
pay for the tensor discrepancy just once. -/
theorem average_price {n k q : ℕ} {a : ℝ}
    (hn : 1 ≤ n) (hk : 200 ≤ k) (hq : q = k/25)
    (room : 16*(k:ℝ) ≤ (n:ℝ)^(1/100000:ℝ)) (ha : 0 ≤ a) :
    2*(a * (n:ℝ)^(-((q:ℝ)/125))) +
      slots n q * √(a^2 * (n:ℝ)^(-(k:ℝ)/4)) ≤
    a * (n:ℝ)^(-(7*(q:ℝ)/1000)) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have pos := zero_lt_one.trans_le one
  have kr : 200 ≤ (k:ℝ) := by exact_mod_cast hk
  have qpos : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr (by omega)
  have qk : 25*(q:ℝ) ≤ k := by exact_mod_cast (by omega : 25*q ≤ k)
  have three : 3 ≤ (n:ℝ)^(1/100000:ℝ) := by linarith only [room,kr]
  have err : slots n q * √(a^2 * (n:ℝ)^(-(k:ℝ)/4)) ≤ a * (n:ℝ)^(-((q:ℝ)/125)) := by
    refine (mul_le_mul_of_nonneg_right (slots_le n q) (sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha, mul_left_comm, Real.sqrt_eq_rpow,
      ← Real.rpow_mul pos.le, ← Real.rpow_natCast, ← Real.rpow_add pos]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le one (by linarith only [qk,qpos])) ha
  refine (add_le_add le_rfl err).trans ?_
  calc
    _ = a * (3 * (n:ℝ)^(-((q:ℝ)/125))) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ha
      refine (mul_le_mul_of_nonneg_right three (by positivity)).trans ?_
      rw [← Real.rpow_add pos]
      exact rpow_le_rpow_of_exponent_le one (by linarith only [qpos])

/-- The tighter form for a kernel whose factor two already includes the
conditional mean of the reciprocal correction. -/
theorem average_price_single {n k q : ℕ} {a : ℝ}
    (hn : 1 ≤ n) (hk : 200 ≤ k) (hq : q = k/25)
    (room : 16*(k:ℝ) ≤ (n:ℝ)^(1/100000:ℝ)) (ha : 0 ≤ a) :
    a * (n:ℝ)^(-((q:ℝ)/125)) +
      slots n q * √(a^2 * (n:ℝ)^(-(k:ℝ)/4)) ≤
    a * (n:ℝ)^(-(7*(q:ℝ)/1000)) := by
  refine le_trans (add_le_add ?_ le_rfl) (average_price hn hk hq room ha)
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- The last two lines of the proof of Lemma 10.1 with the constants
in the reading draft. The outer factor four is the mass bound in
weighted Cauchy–Schwarz. -/
theorem reciprocal_moment_price {n k q : ℕ} {S : Finset (A n)} {r : ℝ}
    (hn : 1 ≤ n) (hk : 200 ≤ k) (hq : q = k/25) (lev : Level S r k)
    (room : 16*(k:ℝ) ≤ (n:ℝ)^(1/100000:ℝ)) :
    4 * (4 * (exp (-(volume S r / 2)) + (n:ℝ)^(-(9*(q:ℝ)/1000))) +
      (n:ℝ)^((q:ℝ) - (k:ℝ)/8)) ≤ ((n:ℝ)^(-(3*(q:ℝ)/1000)))^2 := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have pos := zero_lt_one.trans_le one
  have kr : 200 ≤ (k:ℝ) := by exact_mod_cast hk
  have qpos : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr (by omega)
  have qk : 25*(q:ℝ) ≤ k := by exact_mod_cast (by omega : 25*q ≤ k)
  let R := (n:ℝ)^(-(9*(q:ℝ)/1000))
  have diag : exp (-(volume S r / 2)) ≤ R := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) (reciprocal_price hn hq lev)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_neg pos.le]
    apply Real.rpow_le_rpow_of_exponent_le one
    push_cast
    linarith only [qpos]
  have transfer : (n:ℝ)^((q:ℝ) - (k:ℝ)/8) ≤ R :=
    Real.rpow_le_rpow_of_exponent_le one (by linarith only [qk,qpos])
  have c : 36 ≤ (n:ℝ)^(1/100000:ℝ) := by linarith only [room,kr]
  refine le_trans (b := 36 * R) (by unfold R at diag transfer ⊢; linarith only [diag,transfer]) ?_
  refine (mul_le_mul_of_nonneg_right c (by unfold R; positivity)).trans ?_
  unfold R
  rw [sq, ← Real.rpow_add pos, ← Real.rpow_add pos]
  exact Real.rpow_le_rpow_of_exponent_le one (by linarith only [qpos])

end Babai.Alt.Reading
end

