import Reduction.ReadGain
import Reduction.ReadFibre
import Thirteen.Gram

/-! §6. Group successful words by the predicted prefix inside a fixed
record. The fourth moment is evaluated on the entire record fibre. -/

noncomputable section
open Finset Real Classical
namespace Babai.Alt.Reading.Thirteen

variable {n p q : ℕ} {B : Finset (A n)} {T R : Type} {D : Finset T}
  {ρ : A n × T → R} {ok : A n → T → Prop} {P : Tuples n p}
  {s h L : ℝ} {E : Prop}

/-- The Hilbert–Schmidt norm of the Gram matrix under the uniform
law on the record fibre. Empty fibres have zero probability. -/
def posteriorHS (H : Finset (A n)) (Z : A n → Tuples n q → ℝ) : ℝ :=
  if hH : H.Nonempty then √(energy (gram (Law.uniform hH) Z)) else 0

private lemma draws {H : Finset (A n)} (μ : Law H) (Z : A n → Tuples n q → ℝ) :
    energy (gram μ Z) = μ.mean (fun x => μ.mean (fun y => pairing (Z y) (Z x) ^ 2)) := by
  simp_rw [gram_pair]
  unfold pairing
  rw [μ.linear_sum univ (fun z x => gram μ Z z * squareVec (Z x) z)]
  unfold energy
  exact sum_congr rfl fun z _ => by rw [μ.scale, sq]; rfl

private lemma uniform_draws {H : Finset (A n)} (hH : H.Nonempty)
    (Z : A n → Tuples n q → ℝ) :
    (∑ x ∈ H, ∑ y ∈ H, pairing (Z x) (Z y) ^ 2) =
      (H.card:ℝ)^2 * energy (gram (Law.uniform hH) Z) := by
  have hp : (H.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hH) : 0 < (H.card:ℝ)).ne'
  rw [draws, sum_comm]
  change _ = (H.card:ℝ)^2 * ((H.card:ℝ)⁻¹ *
    ∑ x ∈ H, (H.card:ℝ)⁻¹ * ∑ y ∈ H, pairing (Z y) (Z x) ^ 2)
  rw [← mul_sum]
  field_simp

private lemma hs_scale (H : Finset (A n)) (v : A n) (u w : Tuples n q → ℝ)
    (eq : u = fun y => √(energy u) * w y) :
    posteriorHS H (shifted u v) = posteriorHS H (shifted w v) * energy u := by
  by_cases hH : H.Nonempty
  · let μ := Law.uniform hH
    have scale : gram μ (shifted u v) = fun y => energy u * gram μ (shifted w v) y := by
      funext y
      unfold gram cross
      rw [← μ.scale]
      apply μ.congr
      intro x _
      have scaled (z : Tuples n q) : shifted u v x z = √(energy u) * shifted w v x z :=
        congrFun eq ((v*x) • z)
      rw [scaled y.1, scaled y.2, mul_mul_mul_comm, ← sq, Real.sq_sqrt (energy_nonneg u)]
    simp only [posteriorHS, dif_pos hH]
    rw [scale, energy_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (energy_nonneg u), mul_comm]
  simp only [posteriorHS, dif_neg hH, zero_mul]

/-- The list bounds the number of tested directions. Each successful
word is tested in only one direction, so the cost is the square root of L. -/
theorem success_fibre (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L)
    (hL : 0 ≤ L) (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u : Tuples n q → ℝ) (e : Tuples n p → Tuples n q → ℝ)
    (r : R) (hr : r ∈ (B ×ˢ D).image ρ) :
    ∑ z ∈ Report.cell (B ×ˢ D) ρ r,
        bit (ok v z.2) * gain (shifted u v z.1) (e (observing P v z.1)) ≤
      ∑ _z ∈ Report.cell (B ×ˢ D) ρ r,
        √L * (bit E * posteriorHS (Report.words (B ×ˢ D) ρ r) (shifted u v)) := by
  rw [← rpt.reverse.sum_keep (i:=r) (ok v) (fun x =>
    gain (shifted u v x) (e (observing P v x))), sum_const, nsmul_eq_mul, ← rpt.reverse.size r]
  by_cases good : E
  · let : DecidableEq (Tuples n p) := Classical.typeDecidableEq _
    have hH := Fibre.words_ready hr
    refine (Babai.gram_lists (Z:=shifted u v)
      (Report.keep_sub (W:=B ×ˢ D) (ρ:=ρ) (i:=r) (ok v))
      (observing P v) (rpt.predict r hr v) e).trans_eq ?_
    rw [bit_yes good, one_mul, posteriorHS, dite_eq_left hH, uniform_draws hH,
      Real.sqrt_mul hL, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    ring
  have none : Report.keep (B ×ˢ D) ρ r (ok v) = ∅ :=
    Report.keep_none fun z hz pass => good (valid z.2 (mem_product.mp hz).2 pass)
  simp only [none, sum_empty, bit_no good, zero_mul, mul_zero, le_refl]

/-- Average the inequality over records. Before seeing a record the
word is independent of the auxiliary draws at each fixed v. -/
theorem success_gain (hb : B.Nonempty) (hd : D.Nonempty)
    (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L) (hL : 0 ≤ L)
    (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u w : Tuples n q → ℝ) (eq : u = fun y => √(energy u) * w y)
    (e : Tuples n p → Tuples n q → ℝ) :
    (Law.uniform hd).prob (ok v) *
      (Law.uniform hb).mean (fun x => gain (shifted u v x) (e (observing P v x))) ≤
      √L * (bit E * (Law.uniform (hb.product hd)).mean (fun z =>
        posteriorHS (Report.words (B ×ˢ D) ρ (ρ z)) (shifted w v))) * energy u := by
  let W := B ×ˢ D
  let law := Law.uniform (hb.product hd)
  let f (x : A n) := gain (shifted u v x) (e (observing P v x))
  let g (r : R) := posteriorHS (Report.words W ρ r) (shifted w v)
  have indep : (Law.uniform hd).prob (ok v) * (Law.uniform hb).mean f =
      law.mean (fun z => bit (ok v z.2) * f z.1) := by
    unfold law
    rw [Law.uniform_pair hb hd, ← Law.scale]
    apply Law.congr
    intro x _
    change (Law.uniform hd).mean (fun d => bit (ok v d)) * f x =
      (Law.uniform hd).mean (fun d => bit (ok v d) * f x)
    exact ((Law.uniform hd).times (fun d => bit (ok v d)) (f x)).symm
  rw [indep, ← Law.scale, ← Law.scale, ← Law.times]
  change (W.card:ℝ)⁻¹ * (∑ z ∈ W, bit (ok v z.2) * f z.1) ≤
    (W.card:ℝ)⁻¹ * (∑ z ∈ W, √L * (bit E * g (ρ z)) * energy u)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← Report.fold (W:=W) (ρ:=ρ) (fun z => bit (ok v z.2) * f z.1),
      ← Report.fold (W:=W) (ρ:=ρ) (fun z => √L * (bit E * g (ρ z)) * energy u)]
  apply sum_le_sum
  intro r hr
  refine (Thirteen.success_fibre rpt hL v valid u e r hr).trans_eq ?_
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2, hs_scale _ v u w eq]
  unfold g W
  ring

end Babai.Alt.Reading.Thirteen
end
