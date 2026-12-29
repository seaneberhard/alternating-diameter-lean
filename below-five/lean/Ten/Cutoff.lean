import Ten.TraceGrowth

/-!
# Interpolating falling factorial moments

The cutoff is M + l. On the part with at least this many fixed letters
we can delete u factors at cost M⁻ᵘ. On the rest use the t-th moment.
All estimates are finite and do not require asymptotic error terms.
-/

open Finset
noncomputable section
namespace Ten.Twist

variable {I : Type*} [Fintype I] (w : I → ℝ) (F : I → ℕ)

def mom (r : ℕ) : ℝ := ∑ i, w i * (F i).descFactorial r

theorem lower_tail (f a b : ℕ) {M : ℝ} (hm : 0 ≤ M) (hf : M + ((a+b : ℕ):ℝ) ≤ f) :
    M^b * f.descFactorial a ≤ (f.descFactorial (a+b) : ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hi : M + ((a+b : ℕ):ℝ) ≤ f :=
      le_trans (add_le_add_right (Nat.cast_le.mpr (Nat.le_succ _)) _) hf
    have he : M ≤ ((f - (a+b):ℕ):ℝ) := by
      rw [Nat.cast_sub (show a+b ≤ f by exact_mod_cast (by linarith : ((a+b : ℕ):ℝ) ≤ f))]
      linarith
    rw [show a+(b+1) = a+b+1 by omega,Nat.descFactorial_succ,Nat.cast_mul,pow_succ',mul_assoc]
    exact mul_le_mul he (ih hi) (by positivity) (by positivity)

variable (hw : ∀ i, 0 ≤ w i) {M D : ℝ} (hm : 1 ≤ M)
    {t j h : ℕ} (old : ∀ k ≤ t, mom w F k ≤ 3) (new : mom w F (t+j) ≤ M^j)

include hw hm old new in
theorem intermediate (u : ℕ) :
    mom w F (t+j-u) ≤ 4 * (M + ((t+j : ℕ):ℝ))^(j-u) := by
  by_cases hju : j < u
  · rw [Nat.sub_eq_zero_of_le hju.le,pow_zero,mul_one]
    exact (old _ (by omega)).trans (by norm_num)
  let R : ℝ := M + ((t+j : ℕ):ℝ)
  have hm' : 0 < M := by linarith
  have hr : M ≤ R := by exact le_add_of_nonneg_right (by positivity)
  have hr' : 0 < R := hm'.trans_le hr
  have point (i : I) : M^u * (F i).descFactorial (t+j-u) ≤
      M^u * R^(j-u) * (F i).descFactorial t + (F i).descFactorial (t+j) := by
    rcases le_total (F i : ℝ) R with hf|hf
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [show t+j-u = t+(j-u) by omega,mul_assoc]
      exact mul_le_mul_of_nonneg_left (Ten.Involution.extra _ _ _ hf) (by positivity)
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have e := lower_tail (F i) (t+j-u) u hm'.le
        (by rw [show t+j-u+u = t+j by omega];exact hf)
      rwa [show t+j-u+u = t+j by omega] at e
  have all : M^u * mom w F (t+j-u) ≤
      M^u * R^(j-u) * mom w F t + mom w F (t+j) := by
    unfold mom
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      rw [mul_left_comm (M^u),mul_left_comm (M^u * R^(j-u)),← mul_add]
      exact mul_le_mul_of_nonneg_left (point i) (hw i)
  have e : M^j ≤ M^u * R^(j-u) := by
    calc
      _ = M^u * M^(j-u) := by rw [← pow_add,show u+(j-u)=j by omega]
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_left _ (pow_pos hm' u)
  change _ ≤ M^u * (4 * R^(j-u))
  exact all.trans ((add_le_add (mul_le_mul_of_nonneg_left (old t le_rfl)
    (show 0 ≤ M^u * R^(j-u) by positivity)) (new.trans e)).trans_eq (by ring))

theorem spread {R : ℝ} (hR : 1 ≤ R) (hD : 1 ≤ D)
    (cost : R^(2*j) ≤ D^h) (hj : j ≤ h) (hh : 0 < h) (u : ℕ) :
    (R^(j-u))^2 ≤ D^(h-u) := by
  have he : (j-u)*h ≤ j*(h-u) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    exact Nat.sub_le_sub_left (by rw [mul_comm u]; exact Nat.mul_le_mul_right _ hj) _
  have hr : 0 < R := by linarith
  have hd : 0 < D := by linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hh.ne').mp
  calc
    _ ≤ (R^(2*j))^(h-u) := by
      rw [← pow_mul,← pow_mul,← pow_mul]
      apply pow_le_pow_right₀ hR
      rw [Nat.mul_left_comm (j-u) 2,Nat.mul_assoc 2 j]
      exact Nat.mul_le_mul_left 2 he
    _ ≤ (D^h)^(h-u) := pow_le_pow_left₀ (by positivity) cost _
    _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm h]

include hw hm old new in
theorem interpolate (hD : 1 ≤ D) (cost : (M + ((t+j:ℕ):ℝ))^(2*j) ≤ D^h)
    (hj : j ≤ h) (hh : 0 < h) (u : ℕ) :
    (mom w F (t+j-u))^2 ≤ 16 * D^(h-u) := by
  have hpos : 0 ≤ mom w F (t+j-u) := sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
  refine (pow_le_pow_left₀ hpos (intermediate w F hw hm old new u) 2).trans ?_
  rw [mul_pow,show (4:ℝ)^2 = 16 by norm_num]
  exact mul_le_mul_of_nonneg_left (spread (le_trans hm (le_add_of_nonneg_right (by positivity)))
    hD cost hj hh u) (by norm_num)

end Ten.Twist

#print axioms Ten.Twist.interpolate
