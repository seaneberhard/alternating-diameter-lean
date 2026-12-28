import Thirteen.Support
import Improved.Scale

/-!
# Movement in the ordinary word metric

Paper.tex lines 3211–3226. Using the opening level at n^1.85, the sharp
support bound leaves room for every nonidentity word through n^5.20.
-/

noncomputable section

namespace Six.TraceOrdinary

open Real Filter Vtlean.NonVN Babai.Alt Diameter250

variable {n : ℕ} {S : Finset (A n)}

/-- These are the ordinary word hypotheses for the opening argument. -/
structure Opening (S : Finset (A n)) : Prop where
  gen : Subgroup.closure (S : Set (A n)) = ⊤
  large : (n : ℝ) ^ (6.21999 : ℝ) < diam S
  level : Level S ((n : ℝ) ^ (185/100 : ℝ)) (start n)

/-- The logarithmic factor and the explicit constant in XIII.sharp_support
are absorbed before testing movement. -/
theorem cost (hn : Room n) :
    10^39 * (n : ℝ) * (n : ℝ) ^ (5.20 : ℝ) * Real.log (n : ℝ)^2 ≤
      (n : ℝ) ^ (6.21999 : ℝ) := by
  have hL : 1 ≤ Real.log n := by linarith only [hn.long]
  have hc : (10 : ℝ)^39 ≤ Real.log (n : ℝ)^8 :=
    (show (10 : ℝ)^39 ≤ Real.log n by linarith only [hn.long]).trans
      (le_self_pow₀ hL (by norm_num))
  calc
    _ = (10 : ℝ)^39 * (Real.log n ^ 2 * (n : ℝ) ^ (6.20 : ℝ)) := by
      rw [show (6.20 : ℝ) = 5.20 + 1 by norm_num, Real.rpow_add_one hn.pos.ne']
      ring
    _ ≤ Real.log (n : ℝ)^8 * (Real.log n ^ 2 * (n : ℝ) ^ (6.20 : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add]
      exact hn.power (by norm_num)

theorem Opening.movement (o : Opening S) (hn : Room n)
    (g : A n) (hg : g ∈ ball S ((n : ℝ) ^ (5.20 : ℝ))) (hne : g ≠ 1) :
    n < 4 * (moved g).card := by
  have ht := o.level.restrict (by have := hn.start_low; omega : 3 ≤ start n)
  have htr := ht.radius (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (185/100 : ℝ) ≤ 5.20))
  by_contra! h
  exact o.large.not_ge ((XIII.sharp_support hn.size o.gen (by positivity)
    htr hg hne h).trans (cost hn))

theorem movement : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n : ℝ) ^ (6.21999 : ℝ) < diam S →
      Level S ((n : ℝ) ^ (185/100 : ℝ)) (start n) →
      ∀ g ∈ ball S ((n : ℝ) ^ (5.20 : ℝ)), g ≠ 1 → n < 4 * (moved g).card := by
  filter_upwards [eventually_room] with n hn
  intro S gen hard level
  exact Opening.movement ⟨gen, hard, level⟩ hn

theorem Opening.fixed_cap (o : Opening S) (hn : Room n)
    (g : A n) (hg : g ∈ ball S ((n : ℝ) ^ (5.20 : ℝ))) (hne : g ≠ 1) :
    ((fixed g).card : ℝ) < 3 / 4 * n := by
  have hm := o.movement hn g hg hne
  have hc : 4 * ((fixed g).card : ℝ) < 3 * n := by
    exact_mod_cast (show 4 * (fixed g).card < 3 * n by have := fixed_count g; omega)
  linarith only [hc]

/-- Distinct words in a common ball give the movement hypothesis of
WeightedGap.gap, in the orientation used for the walk. -/
theorem Opening.separated (o : Opening S) (hn : Room n) {r : ℝ} (hr : 0 ≤ r)
    (hr' : 2 * r ≤ (n : ℝ) ^ (5.20 : ℝ))
    (g : A n) (hg : g ∈ ball S r) (h : A n) (hh : h ∈ ball S r) (hne : g ≠ h) :
    (n : ℝ) / 5 ≤ ((h⁻¹ * g).val.support.card : ℝ) := by
  have hm := mem_ball_mul hr hr (mem_ball_inv hh) hg
  rw [← two_mul] at hm
  have hmv := o.movement hn _ (ball_mono hr' hm) (fun he => hne (inv_mul_eq_one.mp he).symm)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5), mul_comm]
  exact_mod_cast (show n ≤ 5 * (moved (h⁻¹ * g)).card by omega)

end Six.TraceOrdinary
