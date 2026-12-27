import CodeProcess

/-! Weight each word by a third for each decoding error. On the event that
the product equals g, both bit choices use the same prediction at g. -/

namespace Diameter250.Faster.Independent.CodeSmall
open CodeProcess

variable {G Ω : Type*} [Group G] [DecidableEq G]

/-- Appending a fixed increment u singles out the previous product g * u⁻¹. -/
private theorem shifted {μ : Law (G × ℕ)} {C : ℝ}
    (ih : ∀ g : G, μ.ex (fun x => if x.1 = g then (1 / 3 : ℝ) ^ x.2 else 0) ≤ C)
    (g u : G) (error : G → ℕ) :
    μ.ex (fun x => if x.1 * u = g then
      (1 / 3 : ℝ) ^ (x.2 + error (x.1 * u)) else 0) ≤ C * (1 / 3 : ℝ) ^ error g := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (g * u⁻¹)) (by positivity))
  rw [← Law.ex_mul_const]
  apply le_of_eq
  apply μ.ex_congr
  intro x
  by_cases he : x.1 * u = g
  · rw [ite_eq_left he, ite_eq_left (eq_mul_inv_iff_mul_eq.mpr he), he, pow_add]
  · rw [ite_eq_right he, ite_eq_right (mt eq_mul_inv_iff_mul_eq.mp he), zero_mul]

/-- The two conditional weights at each target are 1 and 1/3 in some order.
Averaging over the fresh fair bit thus costs exactly a factor of 2/3. -/
theorem small (p : Law (Ω × Ω)) (h : Ω → Ω → G) (guess : G → Ω × Ω → Bool)
    (k : ℕ) (g : G) :
    (CodeProcess.run p h guess k).ex (fun x => if x.1 = g then (1 / 3 : ℝ) ^ x.2 else 0) ≤
      (2 / 3 : ℝ) ^ k := by
  induction k generalizing g with
  | zero =>
    rw [CodeProcess.run, Law.ex_pure]
    split <;> norm_num
  | succ k ih =>
    rw [run_succ_ex, Law.ex_comm]
    apply p.ex_le_const
    intro z
    rw [Law.ex_div_const, Law.ex_add]
    have first := shifted ih g 1 (fun y => if guess y z then 1 else 0)
    simp only [mul_one] at first
    have second := shifted ih g (h z.1 z.2) (fun y => if guess y z then 0 else 1)
    refine (div_le_div_of_nonneg_right (add_le_add first second)
      (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [pow_succ]
    cases guess g z <;> simp <;> apply le_of_eq <;> ring

end Diameter250.Faster.Independent.CodeSmall
