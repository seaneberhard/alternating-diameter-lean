import Reduction.DirectBase

/-! The Gram comparison holds for any fibre law, with no normalisation
or cancellation hypotheses on the test vector. -/

noncomputable section
open Finset Real
namespace Babai.Alt.Direct

variable {n q : ℕ} {B C J : Finset (A n)}

private def diagram (X Y : A n) (z : Tuples n q × Tuples n q) : Vec n q :=
  ((X • z.1, Y • z.1), (X • z.2, Y • z.2))

private lemma diagram_sum (X Y : A n) (D : Vec n q → ℝ) :
    (∑ z, D (diagram X Y z)) ≤ slots n q * √(energy D) := by
  have inj : Function.Injective (diagram (q := q) X Y) := by
    intro a b h
    apply Prod.ext
    · exact (MulAction.toPerm X).injective (congrArg (fun t => t.1.1) h)
    · exact (MulAction.toPerm X).injective (congrArg (fun t => t.2.1) h)
  have h := (sum_sq_le (fun z => D (diagram X Y z))).trans
    (mul_le_mul_of_nonneg_left (energy_on inj D) (Nat.cast_nonneg _))
  rw [Fintype.card_prod, Nat.cast_mul, slots_card, ← sq] at h
  have hs : 0 ≤ slots n q := by unfold slots; positivity
  have e := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs] at e
  exact (le_abs_self _).trans e

private lemma two_draws (ρ : Law J) (Z : A n → Tuples n q → ℝ) :
    energy (gram ρ Z) = ρ.mean (fun X => ρ.mean (fun Y => pairing (Z Y) (Z X) ^ 2)) := by
  simp_rw [gram_pair]
  unfold pairing
  rw [ρ.linear_sum univ (fun z X => gram ρ Z z * squareVec (Z X) z)]
  unfold energy
  exact sum_congr rfl fun z _ => by rw [ρ.scale, sq]; rfl

private lemma gram_draws (ρ : Law J) (u : Tuples n q → ℝ) (v : A n) :
    energy (gram ρ (shifted u v)) =
      ρ.mean (fun X => ρ.mean (fun Y => ∑ z, vec u v (diagram Y X z))) := by
  rw [two_draws]
  refine ρ.congr fun X _ => ρ.congr fun Y _ => ?_
  rw [← square_pair]
  unfold pairing
  refine sum_congr rfl fun z _ => ?_
  simp only [vec, diagram, squareVec, Overlap.moved, shifted, mul_smul]
  exact mul_mul_mul_comm _ _ _ _

private lemma gram_weighted (μ : Law B) (E : A n → Prop) (u : Tuples n q → ℝ) (ρ : Law J) :
    μ.mean (fun v => bit (E v) * energy (gram ρ (shifted u v))) =
      ρ.mean (fun X => ρ.mean (fun Y =>
        ∑ z, μ.mean (fun v => bit (E v) * vec u v (diagram Y X z)))) := by
  simp_rw [gram_draws, ← ρ.scale, mul_sum]
  let F (v X Y : A n) := ∑ z, bit (E v) * vec u v (diagram Y X z)
  rw [μ.swap ρ (fun v X => ρ.mean (F v X))]
  refine ρ.congr fun X _ => ?_
  rw [μ.swap ρ (fun v => F v X)]
  exact ρ.congr fun Y _ => μ.linear_sum univ (fun z v => bit (E v) * vec u v (diagram Y X z))

private lemma delta_entry (μ : Law B) (ν : Law C) (E : A n → Prop)
    (u : Tuples n q → ℝ) (z : Vec n q) :
    μ.mean (fun v => bit (E v) * vec u v z) -
      ν.mean (fun v => bit (E v) * vec u v z) = delta μ ν E u z := by
  have all_weights {R : Finset (A n)} (law : Law R) (f : A n → ℝ) :
      law.mean f = ∑ v, law.weight v * f v := by
    rw [law.weighted]
    exact sum_subset (subset_univ R) fun v _ hv => by rw [law.weight_off hv, zero_mul]
  rw [all_weights μ, all_weights ν, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by rw [diff, mul_assoc, sub_mul]

/-- The loss is the square root of the number of pairs of suffix tuples.
The law ρ may be chosen after the event is specified. -/
theorem gram_transfer (μ : Law B) (ν : Law C) (E : A n → Prop)
    (u : Tuples n q → ℝ) (ρ : Law J) :
    μ.mean (fun v => bit (E v) * energy (gram ρ (shifted u v))) ≤
      ν.mean (fun v => bit (E v) * energy (gram ρ (shifted u v))) +
        slots n q * √(energy (delta μ ν E u)) := by
  rw [gram_weighted, gram_weighted, ← sub_le_iff_le_add', ← ρ.mean_sub]
  apply ρ.cap
  intro X _
  rw [← ρ.mean_sub]
  apply ρ.cap
  intro Y _
  rw [← sum_sub_distrib]
  simp_rw [delta_entry]
  exact diagram_sum Y X _

end Babai.Alt.Direct
end

