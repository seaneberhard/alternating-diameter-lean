import Reduction.ReadPlainOpening

/-! The volume threshold in Proposition 3.1 and the explicit pin budget
in Lemma 3.5. Both refer to the original generating set. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain.Arbitrary

variable {n t : ℕ} {S : Finset (Perms n)} {C R : ℝ}

/-- A threshold for the volume coefficient, depending only on C. -/
def threshold (C : ℝ) : ℝ := 10^60 + 2*C + 4 + exp (10^20 + C)

theorem threshold_one (hc : 1 ≤ C) : 1 ≤ threshold C := by
  unfold threshold
  linarith only [hc, exp_pos (10^20 + C)]

theorem size_of_volume (lo : 1000000000 ≤ n) (hc : 1 ≤ C)
    (big : threshold C * log (n:ℝ)^2 ≤ volume S R) :
    Large n ∧ C ≤ log (n:ℝ) := by
  have L : 1 ≤ log (n:ℝ) := log_three.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ n by omega)))
  have order : Fintype.card (Perms n) ≤ n^n := by
    unfold Perms
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.factorial_le_pow _
  have upper := Real.log_le_log (Vtlean.NonVN.card_pos S R)
    (Nat.cast_le.mpr ((card_le_univ (ball S R)).trans order))
  rw [Nat.cast_pow, Real.log_pow] at upper
  have e := big.trans upper
  have a := threshold_one hc
  have b : threshold C ≤ n := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le L)
    linarith only [e,mul_le_mul_of_nonneg_left L
      (show 0 ≤ threshold C*log (n:ℝ) by positivity)]
  have c : exp (10^20+C) ≤ (n:ℝ) := by
    unfold threshold at b
    linarith only [hc,b]
  have d := Real.log_le_log (exp_pos _) c
  rw [log_exp] at d
  exact ⟨⟨by omega,by linarith only [hc,d]⟩,by linarith only [d]⟩

theorem grid_pins {k : ℕ} (hn : Large n) (hc : 1 ≤ C) (hk : 1000000000 ≤ k)
    (top : k < ⌈C*log (n:ℝ)⌉₊) (step : t ≤ k + Reading.LogRun.jump n ⌈C*log (n:ℝ)⌉₊ k) :
    ((1 + 2*t*⌈log (n:ℝ) / Reading.LogRun.height n k⌉₊ : ℕ):ℝ) ≤ 800001*C*log (n:ℝ) := by
  let H := Reading.LogRun.height n k
  let N := ⌈log (n:ℝ)/H⌉₊
  have hp : 0 < H := by
    have : 10000 ≤ H := Reading.LogRun.tall hn hk
    linarith only [this]
  have lp := hn.plus
  have cp := zero_le_one.trans hc
  have lim : (k:ℝ) ≤ C*log (n:ℝ) := (Nat.lt_ceil.mp top).le
  have khe : (k:ℝ) ≤ 100000*C*H := by
    unfold H Reading.LogRun.height
    rcases le_total (k:ℝ) (log (n:ℝ)) with small|large
    · rw [min_eq_left small]
      linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) k)]
    rw [min_eq_right large]
    linarith only [lim]
  have hi : H ≤ log (n:ℝ) := by
    unfold H Reading.LogRun.height
    linarith only [min_le_right (k:ℝ) (log (n:ℝ)),lp]
  have times : H*N ≤ 2*log (n:ℝ) := by
    have h : (N:ℝ) < log (n:ℝ)/H+1 := Nat.ceil_lt_add_one (div_pos lp hp).le
    have hl : ((N:ℝ)-1)*H < log (n:ℝ) :=
      (lt_div_iff₀ hp).mp (by linarith only [h])
    linarith only [hl,hi]
  have twice : (t:ℝ) ≤ 2*k := by
    have := (Reading.LogRun.jump_bounds hn hk top).2.2
    exact_mod_cast (show t ≤ 2*k by omega)
  have charge : 2*(t:ℝ) ≤ 400000*C*H := by linarith only [twice,khe]
  push_cast
  change 1 + 2*(t:ℝ)*N ≤ _
  linarith only [mul_le_mul_of_nonneg_right charge (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_left times cp,mul_le_mul_of_nonneg_right hc lp.le,hn.L]

/-- At the actual applications of Lemma 3.5 the grid pins and the
independent pools together cost less than 10^6 C log n. -/
theorem all_pins {k : ℕ} {U D : Finset (Fin n)}
    (hn : Large n) (hc : 1 ≤ C) (hk : 1000000000 ≤ k)
    (top : k < ⌈C*log (n:ℝ)⌉₊) (step : t ≤ k + Reading.LogRun.jump n ⌈C*log (n:ℝ)⌉₊ k)
    (grid : U.card ≤ 1 + 2*t*⌈log (n:ℝ)/Reading.LogRun.height n k⌉₊)
    (pools : (D.card:ℝ) ≤ (168*C+80)*log (n:ℝ))
    (rich : 10^6*C * log (n:ℝ)^2 ≤ volume S R) :
    ((U ∪ D).card:ℝ) * log (n:ℝ) < volume S R := by
  have cost := (Nat.cast_le.mpr grid).trans (grid_pins hn hc hk top step)
  exact Plain.pinned_price hn.plus cost pools (by linarith only [hc]) rich

#print axioms all_pins

end Babai.Alt.Reading.Plain.Arbitrary
end
