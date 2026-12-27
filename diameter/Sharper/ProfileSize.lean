import LargeBall

/-!
For the volume profile in Section 5 take b = x, a = x - .0003 and
k = 600000. The floor in the sample size is included in the prefix
ratio bound. The final estimate applies at every radius with the given
volume, so the radius may depend on the generating set.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.ProfileSize

theorem sizes {a b : ℝ} {k : ℕ} (gap : 3/10000 ≤ b-a) (ha : 1/10 ≤ a)
    (hb : b < 1) (hk : 600000 ≤ k) :
    ∀ᶠ n : ℕ in atTop,
      let u := ⌊(n:ℝ)^b/(2*log (n:ℝ))⌋₊
      let t := ⌈(n:ℝ)^a⌉₊
      k+2 ≤ n ∧ k < t ∧ t < u ∧ 3*u ≤ n ∧
      (t:ℝ)/u ≤ (n:ℝ)^(-(3/20000:ℝ)) ∧
      ∀ (S : Finset (A n)) (R : ℝ), (n:ℝ)^b ≤ volume S R →
        (n:ℝ)^u / (ball S R).card ≤ 1/6 := by
  filter_upwards [eventually_room, eventually_ge_atTop (k+2),
    eventually_log ((k:ℝ)+1)] with n hn kn large
  let u := ⌊(n:ℝ)^b/(2*log (n:ℝ))⌋₊
  let t := ⌈(n:ℝ)^a⌉₊
  have np := hn.pos
  have lp := hn.plus
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have budget : 40 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have H : 40 ≤ log (n:ℝ)^9 :=
      (show 40 ≤ log (n:ℝ) by linarith only [hn.L]).trans (le_self_pow₀ L (by decide))
    linarith only [mul_le_mul_of_nonneg_right H lp.le]
  have coeff : 40 * log (n:ℝ) ≤ (n:ℝ)^a :=
    budget.trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [ha])))
  have lo : (n:ℝ)^a ≤ (t:ℝ) := Nat.le_ceil _
  have hi : (t:ℝ) ≤ 2*(n:ℝ)^a :=
    (Nat.ceil_lt_add_one (rpow_pos_of_pos np a).le).le.trans
      (by linarith only [coeff,L])
  have kt : k < t := by
    exact_mod_cast (show (k:ℝ) < (t:ℝ) by linarith only [lo,coeff,large,lp])
  have p := rpow_pos_of_pos np (a+3/20000)
  have le : (n:ℝ)^a ≤ (n:ℝ)^(a+3/20000 : ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by linarith)
  have room : 4*(n:ℝ)^(a+3/20000 : ℝ) ≤ (n:ℝ)^b/(2*log (n:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ (hn.power (by linarith only [gap] :
      a+3/20000 + 1/10^12 ≤ b))
    linarith only [mul_le_mul_of_nonneg_right
      (show 8*log (n:ℝ) ≤ log (n:ℝ)^10 by linarith only [budget,lp]) p.le]
  have flo : (n:ℝ)^b/(2*log (n:ℝ)) < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have fit : 2*(n:ℝ)^(a+3/20000 : ℝ) < (u:ℝ) := by
    linarith only [room,flo,le,coeff,L]
  have tu : t < u := by
    exact_mod_cast (show (t:ℝ) < (u:ℝ) by linarith only [hi,le,fit])
  have fhi : (u:ℝ) * (2*log (n:ℝ)) ≤ (n:ℝ)^b :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have third : 3*u ≤ n := by
    have cap : (n:ℝ)^b ≤ (n:ℝ) := (rpow_le_rpow_of_exponent_le hn.one.le hb.le).trans
      (rpow_one _).le
    have triple := mul_le_mul_of_nonneg_left
      (show 3 ≤ 2*log (n:ℝ) by linarith only [hn.L]) (Nat.cast_nonneg (α:=ℝ) u)
    exact_mod_cast (show 3*(u:ℝ) ≤ (n:ℝ) by linarith only [cap,triple,fhi])
  refine ⟨kn,kt,tu,third,?_,?_⟩
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < u))).mpr
    apply hi.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left fit.le (rpow_pos_of_pos np _).le)
    rw [mul_left_comm, ← rpow_add np, show -(3/20000:ℝ)+(a+3/20000) = a by ring]
  · intro S R vol
    have extra := coeff.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (show a ≤ b by linarith only [gap]))
    have pay : ((u:ℝ)+20)*log (n:ℝ) ≤ volume S R := by
      linarith only [extra,fhi,vol]
    apply ((BallSizes.fibre_budget hn).mpr pay).trans
    rw [rpow_neg np.le, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    have six : 6 ≤ (n:ℝ) := by exact_mod_cast (show 6 ≤ n by omega)
    apply six.trans
    exact (rpow_one (n:ℝ)).symm.le.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

end Diameter250.Faster.Independent.ProfileSize
end
