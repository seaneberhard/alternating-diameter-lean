import Reduction.OverlapBase

/-! Squaring a weighted average exposes two independent copies of the word. -/

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p h : ℕ} {T : Type} {D : Finset T} {B : Finset (A n)}

private lemma pair_corr {X : Type} [Fintype X] (μ : Law B) (E : A n → Prop)
    (Z : A n → X → ℝ) (b : X → ℝ) :
    pairing (corr μ E Z) b = μ.mean (fun v => bit (E v) * pairing (Z v) b) := by
  unfold pairing corr
  simp_rw [Finset.mul_sum]
  rw [μ.linear_sum univ (fun x v => bit (E v) * (Z v x * b x))]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm, ← μ.scale]
  exact μ.congr fun v _ => by ring

private lemma energy_corr {X : Type} [Fintype X] (μ : Law B) (E : A n → Prop)
    (Z : A n → X → ℝ) :
    energy (corr μ E Z) = μ.mean (fun w => μ.mean (fun v =>
      pairing (Z v) (Z w) * bit (E v ∧ E w))) := by
  rw [← pairing_self, pair_corr]
  apply μ.congr
  intro w _
  have flip : pairing (Z w) (corr μ E Z) = pairing (corr μ E Z) (Z w) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [flip, pair_corr, ← μ.scale]
  exact μ.congr fun v _ => by rw [bit_and]; ring

theorem corr_square {X : Type} [Fintype X] (μ : Law B) {π₀ : Law D}
    {E : T → A n → Prop} {P : Tuples n p} {U : ℝ} (joint : Joint π₀ E P U)
    (Z : A n → X → ℝ) (pos : ∀ v w, 0 ≤ pairing (Z v) (Z w)) :
    π₀.mean (fun t => energy (corr μ (E t) Z)) ≤
      U * μ.mean (fun w => μ.mean (fun v => wt P (53/100) v w * pairing (Z v) (Z w))) := by
  simp_rw [energy_corr]
  rw [π₀.swap μ (fun t w => μ.mean (fun v => pairing (Z v) (Z w) *
    bit (E t v ∧ E t w))), ← μ.scale]
  apply μ.mono
  intro w _
  rw [π₀.swap μ (fun t v => pairing (Z v) (Z w) * bit (E t v ∧ E t w)), ← μ.scale]
  apply μ.mono
  intro v _
  rw [π₀.scale]
  exact (mul_le_mul_of_nonneg_left (joint v w) (pos v w)).trans_eq (by ring)

theorem mark_pair (x : Tuples n h) (v w : A n) :
    pairing (mark x v) (mark x w) = bit (v⁻¹ • x = w⁻¹ • x) := by
  unfold pairing mark
  rw [sum_eq_single_of_mem (w⁻¹ • x) (mem_univ _)]
  · rw [bit_yes rfl,mul_one]
  intro z _ hz
  rw [bit_no (Ne.symm hz),mul_zero]

end Babai.Alt.Overlap
end
