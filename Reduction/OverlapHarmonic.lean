import Reduction.OverlapBase

/-!
The single-vector moment for two independent relabellings. Specialise the
incidence cancellation of Harmonic.lean to two factors. Then test against an
arbitrary fixed vector using the shape argument of Covariance.lean.
-/

noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical

variable {n q h k : ℕ} {B : Finset (A n)} {μ : Law B}
  {u : Tuples n q → ℝ} {s : Shape q h}

private lemma two_factors (hs : Full s) (hu : Harmonic u) (norm : energy u ≤ 1) :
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

private lemma two_entry (hk : k+2 ≤ n) (hh : h ≤ 2*q) (hq : 2*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (hs : Full s) (z : Tuples n h) :
    |gram μ (moved u) (pairAt s z)| ≤ (((2*q).factorial:ℝ)+1) * (slots n h)⁻¹ := by
  let P : Tuples n 0 := Fin.castLEEmb (Nat.zero_le n)
  have off : Avoids P (tensor s u) := fun _ _ i => Fin.elim0 i
  have fixed (v : A n) : v • P = P := Function.Embedding.ext (fun i => Fin.elim0 i)
  have b := one_pin (marginal hm hk (show 0+h ≤ k by omega))
    (by unfold precision; positivity) P P z off
  simp only [fun v => bit_yes (fixed v),one_mul,Nat.zero_add] at b
  refine b.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (slots_pos (by omega)).le))
  exact add_le_add ((two_factors hs hu norm).trans (Nat.cast_le.mpr (Nat.factorial_le hh)))
    (precision_mass (by omega) (by omega) (tensor_unit norm s))

theorem harmonic_bound (hk : k+2 ≤ n) (hn : 2*k ≤ n) (hq : 2*q ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (w : A n) :
    μ.mean (fun v => pairing (moved u v) (moved u w) ^ 2) ≤
      patternLoss q * (slots n q)⁻¹ := by
  let g := moved u w
  have gn : energy g ≤ 1 := (energy_action u w).trans_le norm
  have hp := slots_pos (show q ≤ n by omega)
  rw [gram_pair]
  refine (pairing_abs (gram μ (moved u)) (squareVec g)).trans ?_
  unfold patternLoss
  rw [mul_assoc]
  refine shape_sum _ (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity) ?_
  intro b _ hb t ht
  have slot := slots_pos (show b ≤ n by omega)
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
    (two_entry hk hb hq hm hu norm ht z) (abs_nonneg (squareVec g (pairAt t z)))).trans ?_
  rw [← mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (inv_mul_le_iff₀ slot).mpr ((pair_energy (by omega) t g).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) gn) slot.le))

end Babai.Alt.Overlap
end
