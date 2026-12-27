import BallRows

/-!
§4 of towards-five. Use the degree p Rayleigh inequality twice when
constructing BallRows.Rows. If summing the eigenfunction over each last
letter gives a nonzero function, eigen_bound gives the first disjunct.
Otherwise take σ to be the action on the ordered prefixes. The row norms
need not be centred, so use poincare for the preceding gap in the second
disjunct. Equality of expectations identifies the two presentations of
the same law. Neither comparison needs symmetry.
-/

noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.PrefixVariance

variable {n p : ℕ} {B : Finset (A n)} {w : Babai.Law B} {W : Law (A n)}
  {d e : ℝ} {X : Type*} [Fintype X]

/-- Subtracting the same mean in both factors of a correlation. -/
private lemma subtract_mean (g h : X → ℝ) (m : ℝ)
    (hz : Babai.centered (fun x => g x - m)) (hs : ∑ x, h x = ∑ x, g x) :
    Babai.pairing (fun x => g x - m) (fun x => h x - m) =
      Babai.pairing g h - m * ∑ x, g x := by
  unfold Babai.centered at hz
  unfold Babai.pairing
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, hz, zero_mul, sub_zero]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hs]

variable [MulAction (A n) X]

/-- A surviving centred eigenvector at the preceding degree. -/
theorem eigen_bound
    (prev : ∀ g : X → ℝ, Babai.centered g →
      Babai.pairing g (w.act g) ≤ (1-d) * Babai.energy g)
    {f : X → ℝ} (hf : Babai.centered f) (hne : f ≠ 0)
    (he : w.act f = (1-e) • f) : d ≤ e := by
  have pos : 0 < Babai.energy f :=
    lt_of_le_of_ne' (Babai.energy_nonneg f) (fun h => hne (Babai.energy_zero h))
  have h := prev f hf
  have eq : Babai.pairing f (w.act f) = (1-e) * Babai.energy f := by
    rw [he, ← Babai.pairing_self]
    simp only [Babai.pairing, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq] at h
  exact (sub_le_sub_iff_left 1).mp ((mul_le_mul_iff_left₀ pos).mp h)

/-- Counting-measure Poincaré inequality on a finite action. -/
theorem variance [Nonempty X]
    (prev : ∀ f : X → ℝ, Babai.centered f →
      Babai.pairing f (w.act f) ≤ (1-d) * Babai.energy f) (g : X → ℝ) :
    d * ((Fintype.card X : ℝ) * Babai.energy g - (∑ i, g i)^2) ≤
      (Fintype.card X : ℝ) * (Babai.energy g - Babai.pairing g (w.act g)) := by
  let m := (Fintype.card X : ℝ)⁻¹ * ∑ i, g i
  let f := fun i => g i - m
  have hp : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card X : ℝ) * m = ∑ i, g i := mul_inv_cancel_left₀ hp _
  have hc : Babai.centered f := by
    rw [Babai.centered, show f = (fun i => g i - m) from rfl, sum_sub_distrib,
        sum_const, nsmul_eq_mul, card_univ, hm, sub_self]
  have ha : w.act f = fun i => w.act g i - m := by
    funext i
    unfold Babai.Law.act f
    rw [w.mean_sub, w.const]
  have en : Babai.energy f = Babai.energy g - m * ∑ i, g i := by
    rw [← Babai.pairing_self, ← Babai.pairing_self]
    exact subtract_mean g g m hc rfl
  have cor : Babai.pairing f (w.act f) = Babai.pairing g (w.act g) - m * ∑ i, g i := by
    rw [ha]
    exact subtract_mean g (w.act g) m hc (w.act_sum g)
  have gap : d * Babai.energy f ≤ Babai.energy f - Babai.pairing f (w.act f) := by
    linarith only [prev f hc]
  rw [en, cor, sub_sub_sub_cancel_right] at gap
  have h := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
  rw [mul_left_comm _ d, mul_sub, ← mul_assoc _ m, hm, ← sq] at h
  exact h

/-- Convert the scalar gap to the row norm comparison on ordered prefixes. -/
theorem poincare (same : ∀ f, W.ex f = w.mean f)
    (prev : ∀ f : Tuples n p → ℝ, Babai.centered f →
      Babai.pairing f (w.act f) ≤ (1-d) * Babai.energy f)
    (hp : p ≤ n) {σ : A n → Equiv.Perm (Tuples n p)}
    (hσ : ∀ h z, σ h z = h • z) : RowGap.Poincare W.mass σ d := by
  have : Nonempty (Tuples n p) := ⟨Fin.castLEEmb hp⟩
  intro g
  have h : (∑ i, ∑ a, W.mass a * (g i * g (σ a i))) = Babai.pairing g (w.act g) := by
    refine sum_congr rfl fun i _ => ?_
    rw [← W.ex_eq_sum_mass (fun a => g i * g (σ a i)), W.ex_const_mul, same]
    simp only [Babai.Law.act, hσ]
    rfl
  rw [h]
  exact variance prev g


end Diameter250.Faster.Independent.PrefixVariance
end
