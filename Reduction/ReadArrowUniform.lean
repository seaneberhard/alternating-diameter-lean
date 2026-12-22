import Reduction.Patterns

/-! Lemma 10.2. A prescribed inverse prefix leaves a uniform injection
into the complementary letters. Work before division by its probability. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading.Arrow

variable {n k p m : ℕ} {C : Finset (A n)} {ν : Law C}

private lemma split_slots (n p m : ℕ) :
    slots n (p+m) = slots n p * slots (n-p) m := by
  unfold slots
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,Nat.descFactorial_succ,Nat.descFactorial_succ,
      Nat.cast_mul,Nat.cast_mul,ih,Nat.sub_sub]
    ring

/-- Off the prefix the signed average is the full sum divided by the
number of injections into the complementary letters. -/
theorem uniform_apart (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (P R : Tuples n p) (X : Tuples n m) (f : Tuples n m → ℝ)
    (off : Avoids P f) (room : p+m ≤ 2*k) (dis : Apart R X) :
    ν.mean (fun v => bit (v • R = P) * f (v • X)) =
      ν.prob (fun v => v • R = P) * ((∑ x, f x) / slots (n-p) m) := by
  have pin := mix_point (exacts p (by omega)) R P
  rw [slots_card,zero_mul,abs_nonpos_iff,sub_eq_zero] at pin
  erw [joint_test,pin]
  calc
    _ = ∑ x, f x * (slots n (p+m))⁻¹ := by
      apply sum_congr rfl
      intro x _
      by_cases z : f x = 0
      · rw [z,zero_mul,zero_mul]
      have a := prescriptions P R x X (exacts _ room) (off x z) dis
      rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at a
      rw [a]
    _ = _ := by rw [← sum_mul,split_slots,mul_inv,div_eq_mul_inv]; ring

theorem uniform (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0) (big : 4*k ≤ n)
    (P R : Tuples n p) (X : Tuples n m) (f : Tuples n m → ℝ)
    (off : Avoids P f) (room : p+m ≤ 2*k) :
    |ν.mean (fun v => bit (v • R = P) * f (v • X))| ≤
      ν.prob (fun v => v • R = P) * (|∑ x, f x| / slots (n-p) m) := by
  have pos := slots_pos (by omega : m ≤ n-p)
  have nn := ν.prob_nonneg (fun v => v • R = P)
  by_cases dis : Apart R X
  · rw [uniform_apart exacts P R X f off room dis,abs_mul,abs_of_nonneg nn,
      abs_div,abs_of_pos pos]
  have zero (v : A n) : bit (v • R = P) * f (v • X) = 0 := by
    by_cases a : v • R = P
    · have z : f (v • X) = 0 := by
        by_contra nz
        apply dis
        apply Apart.of_smul v
        rw [a]
        exact off _ nz
      rw [z,mul_zero]
    rw [bit_no a,zero_mul]
  rw [ν.congr (fun v _ => zero v),ν.const,abs_zero]
  exact mul_nonneg nn (div_nonneg (abs_nonneg _) pos.le)

end Babai.Alt.Reading.Arrow
end
