import Six.Reduction

/-! The error budget for passing from a family of short routes to the
symmetrized lazy walk and its square. See paper.tex lines 2117 and 2460–2463,
the displacement part of the test at 3228, and the exit price at 3275–3278. -/

noncomputable section
open Real GroupDiameter Babai.Alt Vtlean.NonVN Diameter250
namespace Six.RouteExitEnergy
open TraceFinal OnAlt
variable {n k : ℕ} {b V a : Law (A n)} {z : OnAlt.Vector n k} {d : ℝ}

theorem energy_expectation (z : OnAlt.Vector n k) (p : Law (A n)) :
    Energy z p = p.ex (fun g => D z g ^ 2) := by
  rw [Energy, TraceFinal.energy_eq, Law.ex_eq_sum_mass]

/-- A convolution need not be symmetric. -/
theorem energy_mul (z : OnAlt.Vector n k) (p q : Law (A n)) :
    Energy z (p * q) ≤ 2 * Energy z p + 2 * Energy z q := by
  simp only [energy_expectation, GroupDiameter.ex_mul]
  calc
    _ ≤ p.ex (fun g => q.ex (fun h => 2 * D z g ^ 2 + 2 * D z h ^ 2)) := by
      apply p.ex_mono
      intro g
      apply q.ex_mono
      intro h
      refine (pow_le_pow_left₀ (norm_nonneg _) (D_mul z g h) 2).trans ?_
      nlinarith only [sq_nonneg (D z g - D z h)]
    _ = _ := by simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul]

theorem lazy_energy (z : OnAlt.Vector n k)
    (ha : ∀ f : A n → ℝ, a.ex f = (f 1 + ((b * V).ex f + (b * V).ex (fun h => f h⁻¹))/2)/2) :
    Energy z a = Energy z (b * V) / 2 := by
  rw [energy_expectation, energy_expectation, ha]
  have hone : D z 1 = 0 := by simp [D]
  simp only [hone, D_inv]
  ring

/-- The walk keeps the allowed displacement after the final two steps.
The exponent gap swallows all constant factors uniformly for d ≥ 0. -/
theorem exit_energy
    (ha : ∀ f : A n → ℝ, a.ex f = (f 1 + ((b * V).ex f + (b * V).ex (fun h => f h⁻¹))/2)/2)
    (hn : Diameter250.Room n) (hd : 0 ≤ d)
    (hb : ∀ g ∈ b.support, D z g ≤ (n:ℝ)^(d+0.00005))
    (hV : Energy z V ≤ 4) :
    Energy z (a ^ 2) ≤ ((n:ℝ)^(d+0.0001))^2 := by
  have hE : Energy z b ≤ ((n:ℝ)^(d+0.00005))^2 := by
    rw [energy_expectation]
    exact b.ex_le_const_support (fun g hg => pow_le_pow_left₀ (norm_nonneg _) (hb g hg) 2)
  have h1 : 1 ≤ (n:ℝ)^(d+0.00005) := one_le_rpow hn.one.le (by linarith only [hd])
  have hL : 5 ≤ Real.log (n:ℝ)^10 := by
    have h : 2 ≤ Real.log (n:ℝ) := by linarith only [hn.long]
    exact (by norm_num : (5:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) h _)
  have h5 : 5 * (n:ℝ)^(d+0.00005) ≤ (n:ℝ)^(d+0.0001) :=
    (mul_le_mul_of_nonneg_right hL (zero_le_one.trans h1)).trans (hn.power (by linarith))
  rw [pow_two a]
  refine le_trans (energy_mul z a a) ?_
  rw [lazy_energy z ha]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h5 2)
  nlinarith only [energy_mul z b V, hE, hV, one_le_pow₀ h1 (n := 2)]

end Six.RouteExitEnergy
