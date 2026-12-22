import Reduction.OverlapBase

/-! A light transition column is a quadratic form on the suffix. Bounding
the weighted mean square of this form needs only the suffix second moment. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap

variable {n q h : ℕ} {B C : Finset (A n)} {X : Type} [Fintype X]

private lemma row_cs (f : X → ℝ) (a : X × X → ℝ) (hf : energy f ≤ 1) :
    pairing a (squareVec f) ^ 2 ≤ ∑ i, pairing f (fun j => a (i,j)) ^ 2 := by
  let b (i : X) := pairing f (fun j => a (i,j))
  have e : pairing a (squareVec f) = pairing f b := by
    unfold pairing
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [b,pairing,mul_sum,squareVec]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  exact (pairing_sq f b).trans (mul_le_of_le_one_left (energy_nonneg _) hf)

private lemma column (μ : Law B) (E : A n → Prop) (Z : A n → X → ℝ)
    (hz : ∀ v, energy (Z v) ≤ 1) (a : X × X → ℝ) :
    μ.mean (fun v => bit (E v) * pairing a (squareVec (Z v)) ^ 2) ≤
      energy a * √(energy (corr μ E (fun v => squareVec (Z v)))) := by
  let M := corr μ E (fun v => squareVec (Z v))
  have bound (t : X → ℝ) :
      μ.mean (fun v => bit (E v) * pairing (Z v) t ^ 2) ≤ energy t * √(energy M) := by
    rw [weighted_square μ (fun v => bit (E v)) Z t,mul_comm (energy t)]
    have h := Real.sqrt_le_sqrt (pairing_sq M (squareVec t))
    rw [Real.sqrt_sq_eq_abs,square_energy,Real.sqrt_mul (energy_nonneg _),
      Real.sqrt_sq (energy_nonneg _)] at h
    exact (le_abs_self _).trans h
  refine le_trans (μ.mono (fun v _ => mul_le_mul_of_nonneg_left
    (row_cs (Z v) a (hz v)) (bit_pos (E v)))) ?_
  simp_rw [mul_sum]
  rw [μ.linear_sum univ (fun i v => bit (E v) * pairing (Z v) (fun j => a (i,j)) ^ 2),
    energy_rows a,sum_mul]
  exact sum_le_sum fun i _ => bound (fun j => a (i,j))

theorem light_bound (μ : Law B) (E : A n → Prop) (ν : Law C) {τ : ℝ} (ht : 0 ≤ τ)
    {u : Tuples n q → ℝ} (norm : energy u ≤ 1) (s : Shape q h) (hs : Full s) :
    μ.mean (fun v => bit (E v) * energy (signedTerm ν τ s u v)) ≤
      (slots n h * τ) * √(energy (corr μ E (fun v => squareVec (moved u v)))) := by
  let a (y : Tuples n h) := Babai.marginal (pairAt s) (fun z => ν.light τ z y)
  have small (y : Tuples n h) : energy (a y) ≤ τ :=
    (energy_marginal hs.inj _).trans_le (ν.light_energy ht y)
  have form (v : A n) (y : Tuples n h) :
      signedTerm ν τ s u v y = pairing (a y) (squareVec (moved u v)) := by
    unfold a
    rw [marginal_test]
    exact sum_congr rfl fun z _ => mul_comm _ _
  have hz (v : A n) : energy (moved u v) ≤ 1 := (energy_action u v).trans_le norm
  change μ.mean (fun v => bit (E v) * ∑ y, signedTerm ν τ s u v y ^ 2) ≤ _
  simp_rw [form,mul_sum]
  rw [μ.linear_sum univ (fun y v => bit (E v) * pairing (a y) (squareVec (moved u v)) ^ 2),
    ← slots_card,mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun y _ => (column μ E (moved u) hz (a y)).trans
    (mul_le_mul_of_nonneg_right (small y) (Real.sqrt_nonneg _))

end Babai.Alt.Overlap
end
