import Reduction.ReadPlainCentral
import Reduction.ReadPlainAdvance
import Reduction.ReadPlainSupport

/-!
Section 5. Once the powers of a large-order permutation lie in the ball,
each later level either has the proportional gain or gives a small-support
word. No condition on the parity of the generators is needed.
-/

noncomputable section
open Real Vtlean.NonVN
namespace Babai.Alt.Reading.Plain

variable {n k : ℕ} {S : Finset (Perms n)} {w : Perms n} {r η : ℝ}

/-- The last phase with the power hypothesis of the large-order lemma.
At a later radius the same powers are still available. -/
theorem finish_high_order_powers (hn : Large n) (hr : 1 ≤ r) (law : Level S r k)
    (hp : 0 < η) (small : η ≤ 1/100) (scale : 1000*log (n:ℝ) ≤ η*k)
    (powers : ∀ i : ℕ, 1 ≤ i → i ≤ 6*n → w^i ∈ ball S r) (ho : n^2 < orderOf w) :
    Level S ((n:ℝ)^42*((n:ℝ)^(22000/η : ℝ)*r)) (start n) := by
  have hη : η ≤ 1 := by linarith only [small]
  have hk : 16 ≤ k := by
    exact_mod_cast (show (16:ℝ) ≤ k by
      linarith only [hn.L,scale,mul_le_of_le_one_left (Nat.cast_nonneg k) hη])
  rcases advance_proportional hn hr law hp hη scale with
    done | ⟨j,R,kj,jtop,low,high,l,failed⟩
  · exact done
  have R1 := hr.trans low
  have pay (i : ℕ) (hi : i ≤ 6*n) : w^i ∈ ball S R := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h,pow_zero]
      exact one_ball _ _
    exact ball_mono low (powers i h hi)
  rcases highOrderGainPowers (zero_le_one.trans R1) l (hk.trans kj)
      (by linarith only [hn.L]) (Reading.advance_room hn jtop.le) pay ho small with
    ⟨v,hv,ne,little⟩ | gain
  · have last := boot_small hn R1 (l.restrict (by omega : 3 ≤ j)) hv ne little
    exact last.radius (mul_le_mul (pow_le_pow_right₀ hn.one.le (by decide : 32 ≤ (42:ℕ)))
      high (zero_le_one.trans R1) (by positivity))
  exact (failed.not_ge gain).elim

/-- Pay the factor 6n exactly once, as in the proof of Proposition 5.1. -/
theorem finish_high_order_exact (hn : Large n) (hr : 1 ≤ r) (law : Level S r k)
    (hp : 0 < η) (small : η ≤ 1/100) (scale : 1000*log (n:ℝ) ≤ η*k)
    (hw : w ∈ ball S r) (ho : n^2 < orderOf w) :
    Level S ((n:ℝ)^42*((n:ℝ)^(22000/η : ℝ)*(6*(n:ℝ)*r))) (start n) := by
  have r0 := zero_le_one.trans hr
  have enlarge : r ≤ 6*(n:ℝ)*r :=
    le_mul_of_one_le_left r0 (by linarith only [hn.one])
  refine finish_high_order_powers hn (hr.trans enlarge) (law.radius enlarge)
    hp small scale ?_ ho
  intro i _ hi
  have ci : (i:ℝ) ≤ 6*n := by exact_mod_cast hi
  exact ball_mono (mul_le_mul_of_nonneg_right ci r0) (mem_ball_pow r0 hw)

/-- Round the fixed enlargement up to a power of n for the induction. -/
theorem finish_high_order (hn : Large n) (hr : 1 ≤ r) (law : Level S r k)
    (hp : 0 < η) (small : η ≤ 1/100) (scale : 1000*log (n:ℝ) ≤ η*k)
    (hw : w ∈ ball S r) (ho : n^2 < orderOf w) :
    Level S ((n:ℝ)^(44+22000/η : ℝ)*r) (start n) := by
  have h6 : (6:ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by have := hn.size; omega)
  have cost : (n:ℝ)^(44+22000/η : ℝ)*r =
      (n:ℝ)^42*((n:ℝ)^(22000/η : ℝ)*((n:ℝ)^2*r)) := by
    rw [show (44+22000/η : ℝ) = ((42:ℕ):ℝ)+22000/η+((2:ℕ):ℝ) by push_cast;ring,
      Real.rpow_add hn.pos,Real.rpow_add hn.pos,Real.rpow_natCast,Real.rpow_natCast]
    ring
  rw [cost]
  apply (finish_high_order_exact hn hr law hp small scale hw ho).radius
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 hn.pos.le)
    (zero_le_one.trans hr)

#print axioms finish_high_order

end Babai.Alt.Reading.Plain
end
