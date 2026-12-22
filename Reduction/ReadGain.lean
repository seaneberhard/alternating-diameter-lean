import Reduction.ReadBessel

/-! §11. Pass from the estimate on arbitrary unit directions to the
variational form used by product_rows. Test vectors need not be centred. -/
noncomputable section
open Finset Real
namespace Babai.Alt.Reading
open Direct

variable {n p q : ℕ} {B : Finset (A n)} {T R : Type} {D : Finset T}
  {ρ : A n × T → R} {ok : A n → T → Prop} {P : Tuples n p}
  {s h L : ℝ} {E : Prop}

/-- Normalize a possible test direction, including the zero vector. -/
private lemma direction (e : Tuples n q → ℝ) :
    ∃ t : Tuples n q → ℝ, energy t ≤ 1 ∧ e = fun y => √(energy e) * t y := by
  rcases (energy_nonneg e).eq_or_lt with zero | pos
  · refine ⟨e, by rw [← zero]; norm_num, ?_⟩
    rw [← zero, energy_zero zero.symm]
    ext y
    simp
  refine ⟨fun y => (√(energy e))⁻¹ * e y, ?_, ?_⟩
  · rw [energy_scale, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  ext y
  rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr pos).ne']

private lemma gain_direction (u w e t : Tuples n q → ℝ)
    (eq : u = fun y => √(energy u) * w y)
    (et : e = fun y => √(energy e) * t y) (v x : A n) :
    gain (shifted u v x) e ≤ pairing (shifted w v x) t ^ 2 * √(energy u) ^ 2 := by
  have scale : pairing (shifted u v x) e =
      (√(energy u) * √(energy e)) * pairing (shifted w v x) t := by
    unfold pairing shifted
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    have eq' (z : Tuples n q) : u z = √(energy u) * w z := congrFun eq z
    rw [eq', congrFun et y]
    ring
  rw [gain, scale]
  have a := sq_nonneg (pairing (shifted w v x) t * √(energy u) - √(energy e))
  rw [sub_sq, mul_pow, Real.sq_sqrt (energy_nonneg e)] at a
  linarith only [a]

/-- Use a normalized direction for each possible prefix. The membership
indicator stays inside the estimate, and only the final bound is scaled
back by the energy of the original section. -/
theorem success_gain (hb : B.Nonempty) (hd : D.Nonempty)
    (rpt : Report.Lists (B ×ˢ D) ρ s h ok (observing P) L) (hL : 0 ≤ L)
    (v : A n) (valid : ∀ d ∈ D, ok v d → E)
    (u w : Tuples n q → ℝ) (eq : u = fun y => √(energy u) * w y)
    (e : Tuples n p → Tuples n q → ℝ) :
    (Law.uniform hd).prob (ok v) *
      (Law.uniform hb).mean (fun x => gain (shifted u v x) (e (observing P v x))) ≤
      L * (bit E * (Law.uniform (hb.product hd)).mean (fun z =>
        posteriorNorm (Report.words (B ×ˢ D) ρ (ρ z)) (shifted w v))) * energy u := by
  choose t ht et using fun y => direction (e y)
  have bound := success_average hb hd rpt v valid w t ht
  refine le_trans ?_ (mul_le_mul bound (Real.sq_sqrt (energy_nonneg u)).le (sq_nonneg _)
    (mul_nonneg hL (mul_nonneg (bit_pos E) ?_)))
  · rw [mul_assoc, ← Law.times]
    apply mul_le_mul_of_nonneg_left _ ((Law.uniform hd).prob_nonneg _)
    exact (Law.uniform hb).mono fun x _ =>
      gain_direction u w _ _ eq (et (observing P v x)) v x
  apply Law.lower
  intro z _
  unfold posteriorNorm
  split
  · exact gramNorm_nonneg _
  exact le_rfl

end Babai.Alt.Reading
end
