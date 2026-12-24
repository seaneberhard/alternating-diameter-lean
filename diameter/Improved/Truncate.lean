import Improved.RowNorm

/-!
# Split before choosing the record

Keep the large entries, then project back into the allowed space.
Take the complement inside the same space. This lets the sparse and
bounded parts use unrelated prediction schemes.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}


def part (M : ℝ) (u : Tuples n q → ℝ) : Tuples n q → ℝ :=
  fun y => if M⁻¹ < |u y| then u y else 0

lemma abs_part (M : ℝ) (u : Tuples n q → ℝ) (y) : |part M u y| = spikes M u y := by
  unfold part spikes
  split <;> simp

lemma abs_rest (M : ℝ) (u : Tuples n q → ℝ) (y) : |(u - part M u) y| = low M u y := by
  rw [Pi.sub_apply]
  unfold part low
  split <;> simp

lemma norm_both (M : ℝ) (u : Tuples n q → ℝ) :
    energy (part M u) + energy (u - part M u) = energy u := by
  rw [energy,energy,energy,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [Pi.sub_apply]
  unfold part
  split <;> simp

theorem decompose (a : Valid P u) {M : ℝ} (hM : 0 < M) (hu : energy u ≤ 1) :
    ∃ v w, u = v + w ∧ Valid P v ∧ Valid P w ∧ energy v ≤ 1 ∧ energy w ≤ 1 ∧
      (∑ y, |v y|) ≤ rowCost q * M ∧ ∀ y, |w y| ≤ rowCost q * M⁻¹ := by
  obtain ⟨v,b⟩ := projects P (part M u)
  have c := b.complement a
  have mass := norm_both M u
  have norm : energy v + energy (u - v) ≤ 1 :=
    (add_le_add b.energy_le c.energy_le).trans (mass.le.trans hu)
  refine ⟨v,u-v,(by abel),b.sub,c.sub,
    (le_add_of_nonneg_right (energy_nonneg _)).trans norm,
    (le_add_of_nonneg_left (energy_nonneg _)).trans norm,
    b.sum_bound.trans ?_, c.sup_bound ?_ (by positivity)⟩
  · simp only [abs_part]
    exact mul_le_mul_of_nonneg_left (spikes_sum hM hu) (by unfold rowCost;positivity)
  intro y
  rw [abs_rest]
  exact low_le hM _ _

end Diameter250.Split
