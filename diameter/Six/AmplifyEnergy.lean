import Six.BlockSpectrum

/-! The symmetric amplification of paper.tex lines 1517–1533. The two
squared factors need not commute. Their estimates for the same vector
compose in the order of the word. -/

noncomputable section
namespace Six.AmplifyEnergy
open GroupDiameter Babai.Alt OnAlt WalkCondition WalkPotential WithLp TraceFinal

variable {n j h : ℕ} {z : OnAlt.Vector n j} {μ C : Law (A n)} {r : ℝ}

private theorem copies_mul (g b : A n) (x : Space (A n) j) :
    copies (A n) j (g*b) x = copies (A n) j g (copies (A n) j b x) := by
  rw [map_mul]
  rfl

private theorem mean_mul (p q : Law (A n)) :
    meanOp (copies (A n) j) (p*q).mass =
      (meanOp (copies (A n) j) p.mass).comp (meanOp (copies (A n) j) q.mass) := by
  rw [BlockSpectrum.mass_mix]
  apply LinearMap.ext
  intro x
  exact mean_mix (copies (A n) j) copies_mul _ _ x

/-- Each symmetric square is charged to the energy of a single step. -/
theorem square (z : OnAlt.Vector n j) (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) :
    StepBound (meanOp (copies (A n) j) (μ^2).mass) (toLp 2 z) (2.415 * Energy z μ) := by
  let ρ := copies (A n) j
  have hrep : ∀ g b x, ρ (g*b) x = ρ g (ρ b x) := copies_mul
  have hsym := mean_symmetric ρ hrep hμ
  have hl : IsLaw μ.mass := ⟨μ.mass_nonneg, μ.sum_mass⟩
  have hsq : meanOp ρ (μ^2).mass = meanOp ρ (gram μ.mass) := by
    rw [pow_two, mean_mul]
    apply LinearMap.ext
    intro x
    exact (symmetric_square ρ hrep hsym x).symm
  rw [hsq, Energy, TraceFinal.energy_eq]
  exact symmetric_step ρ hrep hl hsym (toLp 2 z)

/-- Keep distinct prices for the two laws. The initial square appears
one more time than the middle square. -/
theorem weighted (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) (hC : ∀ g, C.mass g⁻¹ = C.mass g) :
    Energy z (((μ^2 * C^2)^h)*μ^2) ≤
      2.415 * (((h:ℝ)+1) * Energy z μ + (h:ℝ) * Energy z C) := by
  let ρ := copies (A n) j
  have hrep : ∀ g b x, ρ (g*b) x = ρ g (ρ b x) := copies_mul
  let p := ((μ^2 * C^2)^h)*μ^2
  have hl : IsLaw p.mass := ⟨p.mass_nonneg, p.sum_mass⟩
  have hu := square z hμ
  have hv := square z hC
  have hh := (((hu.comp hv).pow h).comp hu).displacement
  rw [Energy, TraceFinal.energy_eq]
  unfold D
  rw [mean_displacement ρ hl]
  unfold p
  rw [mean_mul, BlockSpectrum.mass_power, mean_power ρ hrep, mean_mul]
  refine hh.trans_eq ?_
  ring

theorem bound (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) (hC : ∀ g, C.mass g⁻¹ = C.mass g)
    (eμ : Energy z μ ≤ r^2) (eC : Energy z C ≤ r^2) :
    Energy z (((μ^2 * C^2)^h)*μ^2) ≤ 2.415 * (2*(h:ℝ)+1) * r^2 := by
  refine (weighted hμ hC).trans ?_
  calc
    _ ≤ 2.415 * (((h:ℝ)+1) * r^2 + (h:ℝ) * r^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left eμ (by positivity))
        (mul_le_mul_of_nonneg_left eC (by positivity))) (by norm_num)
    _ = _ := by ring

end Six.AmplifyEnergy
