import Reduction.OverlapBase

/-!
# A second moment with the inverse prefix restricted

The two-factor cancellation from Reduction.OverlapHarmonic still applies
with a specified set of pins. As in Reduction.Covariance, sum over shapes
after bounding each signed entry. Only p + 2q arrows are required.
-/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading.Plain
open Classical

variable {n p q h k : ℕ} {B : Finset (A n)} {μ : Law B}
  {u : Tuples n q → ℝ} {s : Shape q h}

private lemma pair_signed (hs : Full s) (hu : Harmonic u) (norm : energy u ≤ 1) :
    |∑ z, tensor s u z| ≤ (h.factorial : ℝ) := by
  let a (j : Bool) (l : Fin q) := if j then s.1 l else s.2 l
  have cov : Incidence.covers a := by
    intro i
    rcases hs i with ⟨l,e⟩ | ⟨l,e⟩
    · exact ⟨true,(Incidence.mem_letters _ _ _).mpr ⟨l,e⟩⟩
    · exact ⟨false,(Incidence.mem_letters _ _ _).mpr ⟨l,e⟩⟩
  have e (z : Tuples n h) : tensor s u z = Incidence.form a u z := by
    rw [Incidence.form,Fintype.prod_bool]
    unfold tensor
    simp_rw [← padded_at u]
    rfl
  simp_rw [e]
  simpa only [Fintype.card_fin] using Incidence.signed a hu norm cov

private lemma pair_entry (hk : k+2 ≤ n) (large : 2*k ≤ n) (hp : p+h ≤ k) (hh : h ≤ 2*q)
    (hm : μ.Mixes (Tuples n k) (precision n k)) {P : Tuples n p}
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (z : Tuples n h) :
    |μ.mean (fun v => bit (pin P F v) * tensor s u (v • z))| ≤
      chargePins n F.card p * (((2*q).factorial:ℝ) + 1) * (slots n h)⁻¹ := by
  have nn : 0 ≤ precision n k := by unfold precision; positivity
  refine (pin_forward (marginal hm hk hp) nn F z (off.tensor hs)).trans ?_
  apply pay_slots (by omega) (by omega) _ (by positivity)
  exact add_le_add ((pair_signed hs hu norm).trans (Nat.cast_le.mpr (Nat.factorial_le hh)))
    (precision_mass (by omega) (by omega) (tensor_unit norm s))

/-- A harmonic second moment retaining the full cost of every pin. -/
theorem pair_saving (hk : k+2 ≤ n) (large : 2*k ≤ n) (hp : p+2*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (P : Tuples n p) (F : Finset (Fin n))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) (w : A n) :
    μ.mean (fun v => bit (pin P F v) * pairing (Overlap.moved u v) (Overlap.moved u w) ^ 2) ≤
      patternLoss q * chargePins n F.card p * (slots n q)⁻¹ := by
  let g := Overlap.moved u w
  have gn : energy g ≤ 1 := (energy_action u w).trans_le norm
  rw [weighted_square]
  let K (x : Tuples n q × Tuples n q) :=
    μ.mean fun v => bit (pin P F v) * squareVec (Overlap.moved u v) x
  let c := chargePins n F.card p * (((2*q).factorial:ℝ)+1)
  have nn : 0 ≤ c := mul_nonneg (chargePins_nn _ _ _) (by positivity)
  have hn := slots_pos (show q ≤ n by omega)
  refine (pairing_abs K (squareVec g)).trans ?_
  have e : patternLoss q * chargePins n F.card p * (slots n q)⁻¹ =
      countShapes q * (c * (slots n q)⁻¹) := by
    unfold patternLoss c
    ring
  rw [e]
  refine shape_sum _ (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity) ?_
  intro b _ hb t ht
  have slot := slots_pos (show b ≤ n by omega)
  have ent (z : Tuples n b) : |K (pairAt t z)| ≤ c * (slots n b)⁻¹ :=
    pair_entry hk large (by omega) hb hm hu norm off F ht z
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ent z)
    (abs_nonneg (squareVec g (pairAt t z)))).trans ?_
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ nn
  exact (inv_mul_le_iff₀ slot).mpr ((pair_energy (by omega) t g).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) gn) slot.le))

end Babai.Alt.Reading.Plain
end
