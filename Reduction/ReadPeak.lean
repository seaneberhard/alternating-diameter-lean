import Reduction.Prediction

/-!
# Selecting a cycle length for the three tests in Section 9

The maximiser and the harmonic sum are those of Decoder.Peak.  The
pointwise estimate below keeps the numerator as well as the denominator
of a ratio of periods.
-/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading

variable {n d e a b : ℕ} {g : A n}

/-- The class of length e has at most f b/a letters when e/d = a/b.
This holds without any coprimality assumption. -/
theorem peak_ratio (p : Decoder.Peak g d) (ha : 0 < a) (h : e*b = d*a) :
    ((colour g e).card:ℝ) ≤ (colour g d).card * (b:ℝ) / a := by
  have eq : (e:ℝ) * b = d * (a:ℝ) := by exact_mod_cast h
  apply (le_div_iff₀ (Nat.cast_pos.mpr ha : (0:ℝ) < a)).mpr
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr p.pos : (0:ℝ) < d)
  calc
    _ = (d:ℝ) * a * (colour g e).card := by ring
    _ = (e:ℝ) * (colour g e).card * b := by rw [← eq]; ring
    _ ≤ (d:ℝ) * (colour g d).card * b :=
      mul_le_mul_of_nonneg_right (p.bound e) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The reduced ratio associated to an actual letter. -/
theorem peak_period_ratio (p : Decoder.Peak g d) (z : Fin n) :
    let e := period g z
    let c := d.gcd e
    ((colour g e).card:ℝ) ≤
      (colour g d).card * ((d / c : ℕ):ℝ) / ((e / c : ℕ):ℝ) := by
  let e := period g z
  let c := d.gcd e
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ p.pos
  have d₁ : c ∣ d := Nat.gcd_dvd_left _ _
  have d₂ : c ∣ e := Nat.gcd_dvd_right _ _
  have he : 0 < e := period_pos g z
  apply peak_ratio p (Nat.div_pos (Nat.le_of_dvd he d₂) hc)
  change e * (d / c) = d * (e / c)
  apply Nat.eq_of_mul_eq_mul_right hc
  rw [mul_assoc, Nat.div_mul_cancel d₁, mul_assoc, Nat.div_mul_cancel d₂, mul_comm]

/-- The exact harmonic loss before the lower power of n is taken. -/
theorem peak_harmonic (p : Decoder.Peak g d) :
    (n:ℝ) ≤ (d:ℝ) * (colour g d).card * (1 + log n) := by
  simpa only [one_dvd,filter_true,card_univ,Fintype.card_fin,Nat.cast_one,one_mul]
    using p.multiples (a:=1) Nat.zero_lt_one

/-- An explicit sufficient size for the logarithmic loss in Section 9. -/
theorem peak_log_bound (hn : 1 ≤ n) (hL : 1200 ≤ log (n:ℝ)) :
    1 + log (n:ℝ) ≤ (n:ℝ)^(6/100:ℝ) := by
  let L := log (n:ℝ)
  have h : 1200 ≤ L := hL
  have h₀ : 0 ≤ L := by linarith
  have h₁ : 1 + L * (3/100) ≤ exp (L * (3/100)) := by
    rw [add_comm]
    exact add_one_le_exp _
  rw [rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  change 1 + L ≤ exp (L * (6/100))
  calc
    _ ≤ (1 + L * (3/100))^2 := by
      nlinarith [mul_le_mul_of_nonneg_left h h₀]
    _ ≤ exp (L * (3/100))^2 := pow_le_pow_left₀ (by positivity) h₁ 2
    _ = _ := by rw [sq, ← exp_add]; congr 1; ring

/-- A nonempty maximal colour, large enough for the prefix comparison.
Both the harmonic bound and the pointwise ratio are retained. -/
theorem peak_exists_large (g : A n) (hn : 1 ≤ n) (hL : 1200 ≤ log (n:ℝ)) :
    ∃ d, Decoder.Peak g d ∧ d ≤ (colour g d).card ∧
      (n:ℝ) ≤ (d:ℝ) * (colour g d).card * (1 + log n) ∧
      (n:ℝ)^(47/100:ℝ) ≤ (colour g d).card ∧
      ∀ e a b : ℕ, 0 < a → e*b = d*a →
        ((colour g e).card:ℝ) ≤ (colour g d).card * (b:ℝ) / a := by
  obtain ⟨d,p⟩ := Decoder.peak_exists g hn
  exact ⟨d,p,p.length,peak_harmonic p,
    p.many le_rfl (peak_log_bound hn hL),fun _ _ _ ha h => peak_ratio p ha h⟩

end Babai.Alt.Reading
