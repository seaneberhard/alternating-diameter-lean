import Reduction.Records

/-! Section 11. The list factor, the absolute error after repetition and
the conversion to a relative error all use counting measure. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading

variable {n k p q j : ℕ} {S : Finset (A n)} {r : ℝ}

/-- The squared norm bound before absorbing the list length in §11. -/
def listFactor (n p q : ℕ) : ℝ :=
  16 * 2^p * (n:ℝ) ^ (3*(1/10000000:ℝ)*p - 3/1000*q)

/-- The assumed upper bound on k already pays for the exponential factor. -/
theorem listFactor_le (hn : 1 ≤ n) (h : 2 ≤ (n:ℝ)^(1/1000000:ℝ))
    (hq : 1 ≤ q) (hp : p ≤ 26*q) :
    listFactor n p q ≤ rate n q (2/1000) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have pref : 16 * (2:ℝ)^p = 2^(p+4) := by rw [pow_add]; ring
  rw [listFactor, pref, rate, ← rpow_neg np.le]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h (p+4))
    (rpow_nonneg np.le _)).trans ?_
  rw [← rpow_mul_natCast np.le, ← rpow_add np]
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
  have a : (p:ℝ) ≤ 26*q := by exact_mod_cast hp
  have b : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr hq
  push_cast
  linarith only [a,b]

/-- Damping acts on squared norms, so the exponent 12j is doubled here. -/
theorem million_le (hn : 1 ≤ n) (hj : j ≤ 27*q) :
    rate n q (2/1000) ^ (1000000 : ℕ) ≤ (((n:ℝ)^(12*j))⁻¹)^2 := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [rate, inv_pow, inv_pow, ← pow_mul, ← rpow_mul_natCast np.le,
    ← rpow_natCast (n:ℝ) (12*j*2)]
  apply inv_anti₀ (by positivity)
  apply rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
  have a : (j:ℝ) ≤ 27*q := by exact_mod_cast hj
  push_cast
  linarith only [a,Nat.cast_nonneg (α:=ℝ) q]

/-- Point masses have norm one, and the loss for relative error is (n)_j. -/
theorem point_price (hn : 1 ≤ n) (hj : j ≤ n) :
    (((n:ℝ)^(12*j))⁻¹)^2 ≤ (precision n j * (Fintype.card (Tuples n j):ℝ)⁻¹)^2 := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ne : Nonempty (Tuples n j) := ⟨Fin.castLEEmb hj⟩
  have pos : (0:ℝ) < Fintype.card (Tuples n j) := Nat.cast_pos.mpr Fintype.card_pos
  have f : (Fintype.card (Tuples n j):ℝ) ≤ (n:ℝ)^j := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n j
  rw [precision, ← mul_inv]
  apply pow_le_pow_left₀ (by positivity)
  apply inv_anti₀ (by positivity)
  refine (mul_le_mul_of_nonneg_left f (pow_nonneg np.le (10*j))).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (by omega)

/-- The common product law is used at every new harmonic level. The
second factor may in particular be uniform on the ball of radius r. -/
theorem power_from_layers (hn : 1 ≤ n) (hk : 400 ≤ k)
    (room : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ)) (hr : 0 ≤ r)
    (μ ν : Law (ball S r)) (hm : μ.Mixes (Tuples n k) (precision n k))
    (new : ∀ j, k < j → j ≤ 51*k/50 →
      OnLayer (μ.product ν (D := ball S (r+r)) (fun _ hx _ hy => mem_ball_mul hr hr hx hy))
        j (listFactor n (j-k/25) (k/25))) :
    Level S (2000000*r) (51*k/50) := by
  let t := 51*k/50
  let q := k/25
  have low : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have big : 2*k ≤ n := by
    suffices 2*(k:ℝ) ≤ (n:ℝ) by exact_mod_cast this
    refine (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _)).trans ?_
    rw [← sq]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) room 2).trans ?_
    rw [← rpow_mul_natCast (Nat.cast_nonneg n)]
    exact rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn) (by norm_num)
  have tk : k ≤ t := by unfold t; omega
  have ht : t+2 ≤ n := by unfold t; omega
  have tq : t ≤ 27*q := by unfold t q; omega
  have len : ∀ x ∈ ball S r, ∀ y ∈ ball S r, x*y ∈ ball S (r+r) :=
    fun _ hx _ hy => mem_ball_mul hr hr hx hy
  have seed : precision n k ^ 2 ≤ rate n q (2/1000) :=
    (pow_le_pow_left₀ (by unfold precision; positivity)
      (precision_le hn (show q ≤ k by unfold q; omega)) 2).trans
      (precision_rate hn (by norm_num))
  have base := (hm.damps.mono seed).right ν len
  have damp := all_layers tk ht base (by
    intro j kj jt f hf
    have factor := listFactor_le hn (low.trans room) (show 1 ≤ q by unfold q; omega)
      (show j-q ≤ 26*q by omega)
    exact (new j kj jt f hf).trans (mul_le_mul_of_nonneg_right factor (energy_nonneg f)))
  have nn : 0 ≤ rate n q (2/1000) := by unfold rate; positivity
  obtain ⟨ξ,hξ⟩ := iterate_damping _ (by positivity) nn damp 1000000
  have ne : Nonempty (Tuples n t) := ⟨Fin.castLEEmb (by omega)⟩
  have advance : Level S ((↑(1000000 : ℕ):ℝ)*(r+r)) t :=
    ⟨ht, ξ, hξ.mixes (pow_nonneg nn _) (by unfold precision; positivity)
      ((million_le hn tq).trans (point_price hn (by omega)))⟩
  exact advance.radius (by push_cast; exact le_of_eq (by ring))

end Babai.Alt.Reading
end

