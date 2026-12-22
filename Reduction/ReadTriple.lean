import Reduction.ReadResidue

/-! Three independent tests, §9. For a fixed intrinsic label z, charge the
first pass to the deterministic list width. The two remaining factors
are probabilities for individual candidates, bounded by the period ratio. -/

noncomputable section

open Finset Vtlean.NonVN

namespace Babai.Alt.Reading

open Classical Decoder

variable {n u d : ℕ} {B : Finset (A n)} {g : A n} {W t : ℝ}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

/-- Independence is only needed between the tests for the *same* candidate.
The candidates for different x may depend on each other arbitrarily. -/
theorem triple_on {Ω : Type} {U : Finset Ω} (h : Trained hb hf l W t) (z : Fin n)
    (hu : U.Nonempty) (test : Ω → Trial n u) (b : ℕ)
    (hAlarm : ∀ x ∈ colour g d, (Law.uniform hu).prob
      (fun v => allows g l (test v) x z) ≤ 2 * W / b) :
    ∑ x ∈ colour g d, (Law.uniform (pool_ready hu 3)).prob
      (fun v => agrees g l (fun i => test (v i)) x z) ≤ W * (2 * W / b)^2 := by
  let μ := Law.uniform hu
  have width : ∑ x ∈ colour g d, μ.prob (fun v => allows g l (test v) x z) ≤ W := by
    simp only [Law.prob]
    rw [← Law.linear_sum μ _ (fun x v => bit (allows g l (test v) x z))]
    exact μ.cap _ _ fun v _ => h.width (test v) z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right width (sq_nonneg (2 * W / (b : ℝ))))
  rw [sum_mul]
  apply sum_le_sum
  intro x hx
  have hiid : (Law.uniform (pool_ready hu 3)).prob
      (fun v => agrees g l (fun i => test (v i)) x z) =
      (μ.prob (fun v => allows g l (test v) x z)) ^ 3 := by
    simpa only [agrees, prod_const, card_univ, Fintype.card_fin] using
      Law.uniform_iid hu (fun _ : Fin 3 => fun v => allows g l (test v) x z)
  rw [hiid, pow_succ' _ 2]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Law.prob_nonneg _ _) (hAlarm x hx) 2) (Law.prob_nonneg _ _)

theorem triple_of_alarm (h : Trained hb hf l W t) (z : Fin n) (b : ℕ)
    (hAlarm : ∀ x ∈ colour g d, (Law.uniform (can_draw hb hf u)).prob
      (fun v => allows g l v x z) ≤ 2 * W / b) :
    ∑ x ∈ colour g d, (run hb hf u 3).prob (fun v => agrees g l v x z) ≤
      W * (2 * W / b)^2 := by
  exact triple_on h z (can_draw hb hf u) id b hAlarm

/-- The denominator of the reduced fraction period(z)/d controls the cost. -/
theorem triple (h : Trained hb hf l W t) (z : Fin n) :
    ∑ x ∈ colour g d, (run hb hf u 3).prob (fun v => agrees g l v x z) ≤
      W * (2 * W / (↑(d / d.gcd (period g z)) : ℝ))^2 :=
  triple_of_alarm h z _ fun _ hx => false_alarm h hx z

/-- Expectation of the actual number of surviving candidates for z. -/
theorem triple_count (h : Trained hb hf l W t) (z : Fin n) :
    (run hb hf u 3).mean (fun v =>
      (((colour g d).filter (fun x => agrees g l v x z)).card : ℝ)) ≤
      W * (2 * W / (↑(d / d.gcd (period g z)) : ℝ))^2 :=
  ((run hb hf u 3).mean_count (colour g d) (fun x v => agrees g l v x z)).trans_le
    (triple h z)

/-- The reading draft indexes the powers of g from 1 through N = n⁴.
The same statement holds throughout the range N ≥ n². -/
theorem triple_shifted {N : ℕ} (h : Trained hb hf l W t) (z : Fin n)
    (hN : (range N).Nonempty) (hm : n^2 ≤ N) :
    ∑ x ∈ colour g d,
      (Law.uniform (pool_ready ((hb.product (pool_ready hf u)).product hN) 3)).prob
        (fun v => agrees g l (fun i => ((v i).1, (v i).2 + 1)) x z) ≤
      W * (2 * W / (↑(d / d.gcd (period g z)) : ℝ))^2 := by
  refine triple_on h z ((hb.product (pool_ready hf u)).product hN)
    (fun v => (v.1, v.2 + 1)) (d / d.gcd (period g z)) ?_
  intro x hx
  rw [Law.prob, Law.uniform_pair (hb.product (pool_ready hf u)) hN]
  exact (Law.uniform _).cap _ _ fun v _ => shifted_alarm hN hx z hm
    (fun y => l v.2 (outcome v) (v.1.val y)) (fun _ => h.1 _ _ _)

end Babai.Alt.Reading
end
