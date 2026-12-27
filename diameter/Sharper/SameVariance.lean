import Coordinates
import SameRow

/-!
In the fixed-degree step, use the same law w for the preceding spectral
gap and the trial function on the larger tuples. The norm of each row
gives a scalar function on the smaller tuples. The variance is in counting
measure, so the estimate applies directly to the mass lost by clipping.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.SameVariance
open Core
variable {n p : ℕ} {B : Finset (A n)} {w : Babai.Law B} {d : ℝ}

/-- Poincaré in counting measure, centred at the uniform mean. -/
theorem variance {Y : Type*} [Fintype Y] [Nonempty Y] [MulAction (A n) Y]
    (prev : ∀ g : Y → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (g : Y → ℝ) :
    d * Babai.energy (fun y => g y - Babai.unif g) ≤
      Babai.energy g - Babai.pairing g (w.act g) := by
  let N := (Fintype.card Y : ℝ)
  let m := Babai.unif g
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hm : N * m = ∑ y, g y := mul_inv_cancel_left₀ pos.ne' _
  have eq : N * Babai.energy (fun y => g y - m) =
      N * Babai.energy g - (∑ y, g y)^2 := by
    calc
      _ = N * (∑ y, (g y ^ 2 - (2*m)*g y + m^2)) := by
        exact congrArg (N * ·) (sum_congr rfl fun _ _ => by ring)
      _ = N * (Babai.energy g - (2*m)*(∑ y, g y) + N*m^2) := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        rfl
      _ = _ := by rw [← hm]; ring
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_left_comm N d, eq]
  exact PrefixVariance.variance prev g

/-- Use this form directly with the heavy-face estimate, before dividing
by d. No reversibility or positivity assumption on the gap is needed. -/
theorem face (hp : p ≤ n)
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (f : Tuples n (p+1) → ℝ) (c : Option (Fin p)) :
    let g := fun y => Real.sqrt (FixedMass.marginal (Coord.face c) f y)
    d * Babai.energy (fun y => g y - Babai.unif g) ≤
      Babai.energy f - Babai.pairing f (w.act f) := by
  have : Nonempty (Tuples n p) := ⟨Fin.castLEEmb hp⟩
  exact (variance prev (fun y => Real.sqrt (FixedMass.marginal (Coord.face c) f y))).trans
    (SameRow.face w f c)

/-- A positive preceding gap bounds the counting variance of each row norm. -/
theorem face_div (hp : p ≤ n) (hd : 0 < d)
    (prev : ∀ g : Tuples n p → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    (f : Tuples n (p+1) → ℝ) (c : Option (Fin p)) :
    let g := fun y => Real.sqrt (FixedMass.marginal (Coord.face c) f y)
    Babai.energy (fun y => g y - Babai.unif g) ≤
      (Babai.energy f - Babai.pairing f (w.act f))/d := by
  exact (le_div_iff₀ hd).mpr ((mul_comm _ d).le.trans (face hp prev f c))

end Diameter250.Faster.Independent.SameVariance
end
