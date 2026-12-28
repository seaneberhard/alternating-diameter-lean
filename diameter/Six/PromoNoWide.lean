import Six.PromoShift

/-!
# Counting narrow answers with no wide tests

In the case t = 0 of paper.tex 3030–3040, the narrow width estimate works
on the full period range. Each output contributes a gcd term and a term
for the last partial shift block.
-/

noncomputable section
namespace Six.PromoNoWide

open Finset Six.CyclePredict Six.PromoShift Six.PromoFalse

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {u : Equiv.Perm α} {d N : ℕ}

/-- The first list supplies the total mass, the second the pointwise
estimate. The allowed pairs may be restricted arbitrarily before applying
the two tests. -/
theorem shifted_list (peak : Peak u d) {Δ R : ℝ}
    (hn : 0 < N) (hcut : ((colour u d).card : ℝ) ≤ 2 * Δ * N)
    (hΔ : 0 ≤ Δ) (hR : 0 ≤ R)
    (T T' : (Fin 0 → Fin N) → α → Finset α)
    (hT : ∀ w y, ((T w y).card : ℝ) ≤ R)
    (hT' : ∀ w y, ((T' w y).card : ℝ) ≤ R)
    (allowed : α → (Fin 0 → Fin N) → Finset (colour u d)) :
    (narrow u d hn T).joint (narrow u d hn T') (fun _ => (N : ℝ)⁻¹ ^ (0 : ℕ))
      (fun w s s' => ∑ x, (((narrow u d hn T).answers (narrow u d hn T')
        allowed w s s' x).card : ℝ)) ≤
      3 * R ^ 2 * ((colour u d).card * (1 + Real.log (Fintype.card α)) * d.divisors.card) +
      3 * (Fintype.card α : ℝ) * R ^ 2 * Δ := by
  let ρ (z : α) := (d.gcd (period u z) : ℝ) / d
  let P : Fin 0 → Kernel u d := Fin.elim0
  let A := narrow u d hn T
  let B := narrow u d hn T'
  have hm (z : α) (w : Fin 0 → Fin N) : (panel hn P z).mass w = (N : ℝ)⁻¹ ^ (0 : ℕ) := by
    simp [TestLaw.mass]
  rw [Narrow.expected_size (panel hn P) A B _ allowed hm]
  calc
    _ ≤ ∑ z : α, (3 * R ^ 2 * ρ z + 3 * R ^ 2 * Δ) := by
      refine sum_le_sum fun z _ => ?_
      have hr : 0 ≤ ρ z := by unfold ρ; positivity
      have hb (w : Fin 0 → Fin N) (x : colour u d) :
          0 ≤ B.prob z w x ∧ B.prob z w x ≤ R * (3 * max (ρ z) Δ) := by
        refine ⟨B.prob_nonneg z w x, ?_⟩
        rw [show B = narrow u d hn T' from rfl, narrow_prob]
        exact peak_narrow peak hn hcut (T' w) (hT' w) x.property z
      have hd : 0 ≤ R * (3 * max (ρ z) Δ) :=
        mul_nonneg hR (mul_nonneg (by norm_num) (hr.trans (le_max_left _ _)))
      have bound := (panel hn P z).large_bound hd (A.prob_nonneg z)
        (fun w => A.prob_sum z w (narrow_width hn T hT z w)) hb
        (fun w x => if x ∈ allowed z w then 1 else 0) (by intro w x; split <;> norm_num)
      simp only [mul_ite, mul_one, mul_zero] at bound
      refine bound.trans ?_
      have hmax : max (ρ z) Δ ≤ ρ z + Δ :=
        max_le (le_add_of_nonneg_right hΔ) (le_add_of_nonneg_left hr)
      calc
        _ = 3 * R ^ 2 * max (ρ z) Δ := by ring
        _ ≤ 3 * R ^ 2 * (ρ z + Δ) := mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = _ := mul_add _ _ _
    _ = 3 * R ^ 2 * (∑ z, ρ z) + 3 * (Fintype.card α : ℝ) * R ^ 2 * Δ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left peak.gcd_sum (by positivity)) _

end Six.PromoNoWide
