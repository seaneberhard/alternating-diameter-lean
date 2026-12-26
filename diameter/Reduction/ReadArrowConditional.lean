import Reduction.ReadArrowGram
import Reduction.ReadArrowPair

/-! The conditional trace bound of Lemma 10.3. Keep the prescribed
prefix as an indicator throughout and average the diagonal separately. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow

variable {n k p q : ℕ} {C S J : Finset (A n)} {ν : Law C}
  {u : Tuples n q → ℝ} {r : ℝ}

/-- Interchange the outer draw with two independent uniform draws.
Even a singleton fibre is allowed. The diagonal costs exactly the
conditional event probability times the reciprocal cardinality. -/
theorem two_draw_bound (hj : J.Nonempty) (E : A n → Prop)
    (f : A n → A n → A n → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (diag : ∀ v x, f v x x ≤ 1)
    (other : ∀ x ∈ J, ∀ y ∈ J, x ≠ y →
      ν.mean (fun v => bit (E v) * f v x y) ≤ ν.prob E * d) :
    ν.mean (fun v => bit (E v) * (Law.uniform hj).mean (fun x =>
      (Law.uniform hj).mean (fun y => f v x y))) ≤ ν.prob E * ((J.card:ℝ)⁻¹+d) := by
  let ρ := Law.uniform hj
  let g (v x y : A n) := bit (E v) * f v x y
  have point (x : A n) (hx : x ∈ J) (y : A n) (hy : y ∈ J) :
      ν.mean (fun v => g v x y) ≤ ν.prob E * (bit (y = x) + d) := by
    by_cases eq : x = y
    · subst y
      rw [bit_yes rfl]
      refine le_trans (b := ν.prob E) ?_
        (le_mul_of_one_le_right (ν.prob_nonneg _) (le_add_of_nonneg_right hd))
      exact ν.mono (fun v _ => mul_le_of_le_one_right (bit_pos _) (diag v x))
    rw [bit_no (Ne.symm eq), zero_add]
    exact other x hx y hy eq
  have mass (x : A n) (hx : x ∈ J) : ρ.mean (fun y => bit (y = x)) = (J.card:ℝ)⁻¹ := by
    change (J.card:ℝ)⁻¹ * ∑ y ∈ J, bit (y = x) = _
    rw [sum_eq_single_of_mem x hx (fun _ _ ne => bit_no ne), bit_yes rfl, mul_one]
  change ν.mean (fun v => bit (E v) * ρ.mean (fun x => ρ.mean (fun y => f v x y))) ≤ _
  simp_rw [← ρ.scale]
  rw [ν.swap ρ (fun v x => ρ.mean (g v x))]
  apply ρ.cap
  intro x hx
  rw [ν.swap ρ (fun v => g v x)]
  refine (ρ.mono (point x hx)).trans_eq ?_
  rw [ρ.scale,ρ.mean_add,mass x hx,ρ.const]

end Babai.Alt.Reading.Arrow
end
