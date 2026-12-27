import BuildWalk

noncomputable section
open Finset
namespace Diameter250.Faster.Independent.MiniLaw

/-- Normalize a positive linear functional by its value on the constant one.
The masses are its normalized values on the singleton indicators. -/
theorem law_of_positive {I : Type} [Fintype I] (l : (I → ℝ) →ₗ[ℝ] ℝ)
    (hl : ∀ x, 0 ≤ x → 0 ≤ l x) (h1 : 0 < l 1) :
    ∃ μ : Law I, ∀ x, μ.ex x = l x / l 1 := by
  classical
  let e : I → I → ℝ := fun i j => if i = j then 1 else 0
  have lin (x : I → ℝ) : l x = ∑ i, l (e i) * x i := by
    have hx : ∑ i, x i • e i = x := by
      funext j
      simp [sum_apply, e]
    calc
      l x = l (∑ i, x i • e i) := congrArg l hx.symm
      _ = ∑ i, l (e i) * x i := by
        rw [map_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
  let p : I → ℝ := fun i => l (e i) / l 1
  have hp (i : I) : 0 ≤ p i := by
    refine div_nonneg (hl _ ?_) h1.le
    intro j
    change (0 : ℝ) ≤ if i = j then 1 else 0
    split <;> norm_num
  have hsum : ∑ i, p i = 1 := by
    have h : l 1 = ∑ i, l (e i) := by simpa using lin 1
    dsimp [p]
    rw [← sum_div, ← h, div_self h1.ne']
  refine ⟨Law.ofFinset univ p (fun i _ => hp i) hsum, fun x => ?_⟩
  change ∑ i, l (e i) / l 1 * x i = l x / l 1
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, ← lin]

end Diameter250.Faster.Independent.MiniLaw
