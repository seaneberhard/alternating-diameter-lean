import Reduction.OverlapBase

/-! The large entries of the transition matrix are paid for by collisions of
the inverse images. We keep the indicator of prefix success unnormalised. -/

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical

variable {n h : ℕ} {B C : Finset (A n)} {ν : Law C} {τ β : ℝ}

private lemma row_energy (tail : ν.Tail (Tuples n h) τ β) :
    energy (ν.heavyRow τ : Tuples n h → ℝ) ≤ slots n h * β := by
  have size : ∑ z : Tuples n h, ν.heavyRow τ z ≤ slots n h * β := by
    unfold Law.heavyRow
    rw [sum_comm,← slots_card]
    exact tail
  refine le_trans (sum_le_sum ?_) size
  intro z _
  have nn : 0 ≤ ν.heavyRow τ z := sum_nonneg fun _ _ => ν.heavy_nn _ _ _
  have one : ν.heavyRow τ z ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (ν.mass_sum (fun g => g⁻¹ • z)
      (D:=univ) (fun _ _ => mem_univ _)).le
    intro y _
    refine ((le_add_of_nonneg_left (ν.light_nn τ z y)).trans_eq
      (ν.split_kernel τ z y)).trans ?_
    exact ν.prob_mono (fun g _ e => inv_smul_eq_iff.mpr e.symm)
  rw [sq]
  exact mul_le_of_le_one_left nn one

private lemma row_pair (μ : Law B) (E : A n → Prop)
    (tail : ν.Tail (Tuples n h) τ β) (x : Tuples n h) :
    μ.mean (fun v => bit (E v) * ν.heavyRow τ (v⁻¹ • x)) ≤
      √(slots n h * β) * √(energy (corr μ E (mark x))) := by
  let b : Tuples n h → ℝ := ν.heavyRow τ
  have e (v : A n) : bit (E v) * b (v⁻¹ • x) =
      ∑ z, b z * (bit (E v) * mark x v z) := by
    rw [sum_eq_single_of_mem (v⁻¹ • x) (mem_univ _) (fun _ _ ne => by
      rw [mark,bit_no (Ne.symm ne),mul_zero,mul_zero]),mark,bit_yes rfl,mul_one,mul_comm]
  change μ.mean (fun v => bit (E v) * b (v⁻¹ • x)) ≤ _
  rw [μ.congr (fun v _ => e v),μ.linear_sum univ
    (fun z v => b z * (bit (E v) * mark x v z))]
  simp_rw [μ.scale]
  have a := Real.sqrt_le_sqrt (pairing_sq b (corr μ E (mark x)))
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (energy_nonneg _)] at a
  exact ((le_abs_self _).trans a).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (row_energy tail)) (Real.sqrt_nonneg _))

/-- The collision bound controls the averaged square of the heavy part,
including the correct weight of each tuple in the original section. -/
theorem heavy_bound (μ : Law B) (E : A n → Prop) {ν : Law C} {τ β : ℝ}
    (tail : ν.Tail (Tuples n h) τ β) (f : Tuples n h → ℝ) :
    μ.mean (fun v => bit (E v) * energy (fun y : Tuples n h =>
      ∑ z, ν.heavy τ z y * f (v • z))) ≤
    ∑ x : Tuples n h, (f x)^2 * (√(slots n h * β) * √(energy (corr μ E (mark x)))) := by
  have each (v : A n) : energy (fun y : Tuples n h =>
      ∑ z, ν.heavy τ z y * f (v • z)) ≤
      ∑ x : Tuples n h, (f x)^2 * ν.heavyRow τ (v⁻¹ • x) := by
    let g (z : Tuples n h) := f (v • z)
    have j : energy (fun y : Tuples n h => ∑ z, ν.heavy τ z y * g z) ≤
        ν.mean (fun a => energy (ν.omitted g τ a)) := by
      unfold energy
      rw [ν.linear_sum univ (fun y a => (ν.omitted g τ a y)^2)]
      refine sum_le_sum fun y _ => ?_
      exact (congrArg (fun s : ℝ => s^2) (ν.heavy_apply g τ y)).le.trans
        (ν.jensen (fun a => ν.omitted g τ a y))
    rw [ν.lost] at j
    refine j.trans_eq ?_
    rw [← Equiv.sum_comp (MulAction.toPerm v : Equiv.Perm (Tuples n h))
      (fun x => (f x)^2 * ν.heavyRow τ (v⁻¹ • x))]
    exact sum_congr rfl fun z _ => by
      change ν.heavyRow τ z * f (v • z)^2 = f (v • z)^2 * ν.heavyRow τ (v⁻¹ • v • z)
      exact (mul_comm _ _).trans (congrArg (fun y : Tuples n h =>
        f (v • z)^2 * ν.heavyRow τ y) (inv_smul_smul v z).symm)
  refine (μ.mono (fun v _ => mul_le_mul_of_nonneg_left (each v) (bit_pos (E v)))).trans ?_
  simp_rw [mul_sum]
  rw [μ.linear_sum univ (fun x v => bit (E v) * ((f x)^2 * ν.heavyRow τ (v⁻¹ • x)))]
  refine sum_le_sum fun x _ => ?_
  simp_rw [mul_left_comm (bit (E _)) ((f x)^2)]
  rw [μ.scale]
  exact mul_le_mul_of_nonneg_left (row_pair μ E tail x) (sq_nonneg _)

end Babai.Alt.Overlap
end
