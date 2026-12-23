import Improved.Smooth

/-!
# Price of the final smoothing step

An exponent of 17/2 in the slice ratio suffices. The fourth power of n
is spent on testing all pairs and repairing atypical configurations.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Slices
variable {n k d t a u : ℕ} {r R : ℝ} {S : Finset (A n)}

lemma contributions (hn : Room n) (size : d+6 ≤ 10*k)
    (ratio : ((a:ℝ)/u)^d ≤ ((n:ℝ)^(17/2:ℝ))⁻¹) :
    precision n k * (2*1) * (((n:ℝ)+1)*(n:ℝ)^d) + (√((a:ℝ)/u))^d * (2*1) ≤
       6*((n:ℝ)^(17/4:ℝ))⁻¹ := by
  have p := hn.pos
  have small : (n:ℝ)^(d+1) * precision n k ≤ ((n:ℝ)^(17/4:ℝ))⁻¹ := by
    rw [precision,←div_eq_mul_inv,div_le_iff₀ (by positivity),←div_eq_inv_mul,
      le_div_iff₀ (by positivity),←Real.rpow_natCast (n:ℝ) (d+1),
      ←Real.rpow_natCast (n:ℝ) (10*k),←rpow_add p]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    have z := Nat.cast_le (α:=ℝ) |>.mpr size
    push_cast at z ⊢
    linarith only [z]
  have big : (√((a:ℝ)/u))^d ≤ ((n:ℝ)^(17/4:ℝ))⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_right_comm,Real.sq_sqrt (by positivity),inv_pow,sq,←rpow_add p,
      show (17:ℝ)/4+17/4=17/2 by norm_num]
    exact ratio
  rw [pow_succ] at small
  have e : 0 ≤ precision n k := by unfold precision;positivity
  linarith only [small,big,mul_le_mul_of_nonneg_right hn.one.le
    (show 0 ≤ precision n k * (n:ℝ)^d by positivity)]

lemma overhead (hn : Room n) (tu : t ≤ u) (positive : 1 ≤ t)
    (hu : (u:ℝ) ≤ log (n:ℝ)^2) :
    8*t*(4*(u:ℝ)*(u+1))*6 * (n:ℝ)^4 < (n:ℝ)^(17/4:ℝ) := by
  have l := hn.plus
  have p := hn.pos
  have f : (u:ℝ)+1 ≤ 2*(u:ℝ) := by
    linarith only [Nat.one_le_cast (α:=ℝ) |>.mpr (positive.trans tu)]
  have z : 8*t*(4*(u:ℝ)*(u+1))*6 ≤ log (n:ℝ)^10 := by
    calc
      _ ≤ 8*(log (n:ℝ)^2)*(4*(log (n:ℝ)^2)*(2*(log (n:ℝ)^2)))*6 := by
        have t1 := (Nat.cast_le (α:=ℝ) |>.mpr tu).trans hu
        have y := f.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
        gcongr
      _ ≤ _ := by
        have w : 384 ≤ log (n:ℝ)^4 :=
          (by linarith only [hn.L] : 384 ≤ log (n:ℝ)).trans (le_self_pow₀
            (by linarith only [hn.L]) (by decide))
        linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ log (n:ℝ)^6 by positivity)]
  apply (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (n:ℝ)^4)).trans_lt
  rw [←Real.rpow_natCast (n:ℝ) 4]
  exact (hn.power (y:=41/10) (by norm_num)).trans_lt
    (rpow_lt_rpow_of_exponent_lt hn.one (by norm_num))

lemma sufficient (hn : Room n) (size : d+6 ≤ 10*k) (tu : t ≤ u) (positive : 1 ≤ t)
    (hu : (u:ℝ) ≤ log (n:ℝ)^2)
    (ratio : ((a:ℝ)/u)^d ≤ ((n:ℝ)^(17/2:ℝ))⁻¹) :
    (n:ℝ)*(2*t*((n:ℝ)^2*(4*n*cost n k a u d))) < 1 := by
  have p := hn.pos
  have f := overhead hn tu positive hu
  have a₁ := contributions hn size ratio
  unfold cost penalty
  have g := mul_le_mul_of_nonneg_left a₁
    (show 0 ≤ 8*t*(4*(u:ℝ)*(u+1))*(n:ℝ)^4 by positivity)
  have z := (div_lt_one (rpow_pos_of_pos p _)).mpr f
  rw [div_eq_mul_inv] at z
  linarith only [z,g]

theorem volume_step (hn : Room n) (hs : r ≤ 2*R)
    (hR : 1 ≤ R) (hr : 0 ≤ r) (l : Level S r k) (hk : 4 ≤ k) (ht : k < t)
    (small : 3*t ≤ n) (htu : t ≤ u) (hu : u < n) (bound : (u:ℝ) ≤ log (n:ℝ)^2)
    (he : u*log (n:ℝ) < volume S R)
    (ratio : ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^(17/2:ℝ))⁻¹) :
    Level S ((n:ℝ)^32*(2*R)) (start n) ∨
      Reaches (ball S (12*(t:ℝ)^2*(2*R+2*r))) (Tuples n t) := by
  by_cases c : Level S ((n:ℝ)^32*(2*R)) (start n)
  · exact .inl c
  obtain ⟨h,e⟩ := Boot.fixers hn.toLarge hR ((l.restrict (by omega)).radius hs) he c
  have hn' := hn.size
  have a : Nest.Range n k (t-1) u (k-1) := ⟨by omega,l.1,by omega,by omega,hu,by omega⟩
  have b := ordinary hr (by linarith) e l a le_rfl
  refine .inr (repair b (by positivity) small (by omega)
    (sufficient hn (by omega) htu (by omega) bound (le_trans ?_ ratio)))
  gcongr
  omega

end Diameter250.Slices
