import Six.Promotion
import Six.BlockSpectrum

/-!
Symmetry and ordinary length in the amplification of paper.tex, lines
1517–1537. The two expressions for the amplified law are equal even when
the two laws are not symmetric.
-/

noncomputable section

namespace Six.AmplifyLength

open GroupDiameter Babai.Alt BlockNext

variable {n : ℕ}

theorem eq (μ C : Law (A n)) (h : ℕ) :
    (μ ^ 2 * C ^ 2) ^ h * μ ^ 2 = μ * ((μ * C) * (C * μ)) ^ h * μ := by
  induction h with
  | zero => simp [pow_two]
  | succ h ih =>
    rw [pow_succ' (μ ^ 2 * C ^ 2), mul_assoc, ih, pow_succ' ((μ * C) * (C * μ))]
    simp only [pow_two, mul_assoc]

private def rev (μ : Law (A n)) := μ.map (·⁻¹)

private theorem rev_mul (μ ν : Law (A n)) : rev (μ * ν) = rev ν * rev μ := by
  apply Law.ext'
  intro f
  simp only [rev, Law.ex_map, ex_mul, mul_inv_rev]
  exact Law.ex_comm μ ν _

private theorem rev_pow (μ : Law (A n)) (h : ℕ) : rev (μ ^ h) = (rev μ) ^ h := by
  induction h with
  | zero =>
    rw [pow_zero, pow_zero]
    apply Law.ext'
    intro f
    change ((Law.pure (1 : A n)).map (·⁻¹)).ex f = (Law.pure 1).ex f
    rw [Law.ex_map, Law.ex_pure, inv_one, Law.ex_pure]
  | succ h ih => rw [pow_succ, rev_mul, ih, pow_succ']

private theorem rev_mass (μ : Law (A n)) (b : A n) : (rev μ).mass b = μ.mass b⁻¹ := by
  have e := Law.mass_map_of_injective μ (f := fun g => g⁻¹) inv_injective b⁻¹
  rw [inv_inv] at e
  exact e

theorem symmetric (μ C : Law (A n)) (h : ℕ)
    (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) (hC : ∀ g, C.mass g⁻¹ = C.mass g) :
    ∀ b, ((μ ^ 2 * C ^ 2) ^ h * μ ^ 2).mass b⁻¹ =
      ((μ ^ 2 * C ^ 2) ^ h * μ ^ 2).mass b := by
  have eμ : rev μ = μ := Law.ext_mass fun g => (rev_mass μ g).trans (hμ g)
  have eC : rev C = C := Law.ext_mass fun g => (rev_mass C g).trans (hC g)
  intro b
  rw [eq, ← rev_mass]
  simp only [rev_mul, rev_pow, eμ, eC, mul_assoc]

theorem bound (ord : WalkState.Ordinary (A n)) (μ C : Law (A n)) (h : ℕ) {r : ℝ}
    (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) (hC : ∀ g, C.mass g⁻¹ = C.mass g)
    (sμ : ∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * r^2)
    (sC : ∀ b, C.mass b ≠ 0 → ord.L b ≤ ord.R * r^2) :
    let M := (μ ^ 2 * C ^ 2) ^ h * μ ^ 2
    (∀ b, M.mass b⁻¹ = M.mass b) ∧
    (∀ b, M.mass b ≠ 0 → ord.L b ≤ 2 * (2*(h:ℝ) + 1) * ord.R * r^2) := by
  refine ⟨symmetric μ C h hμ hC, ?_⟩
  let a := ord.R * r^2
  have sq (p : Law (A n)) (hp : LengthBound ord.L p.mass a) :
      LengthBound ord.L (p ^ 2).mass (2 * a) := by
    rw [BlockSpectrum.mass_power]
    simpa using hp.power ord.unit ord.sub 2
  have pair : LengthBound ord.L (μ ^ 2 * C ^ 2).mass (2*a + 2*a) := by
    rw [BlockSpectrum.mass_mix]
    exact (sq μ sμ).mix (sq C sC) ord.sub
  have many : LengthBound ord.L ((μ ^ 2 * C ^ 2) ^ h).mass ((h:ℝ) * (2*a + 2*a)) := by
    rw [BlockSpectrum.mass_power]
    exact pair.power ord.unit ord.sub h
  change LengthBound ord.L ((μ ^ 2 * C ^ 2) ^ h * μ ^ 2).mass _
  rw [BlockSpectrum.mass_mix]
  exact (many.mix (sq μ sμ) ord.sub).mono (le_of_eq (by unfold a; ring))

end Six.AmplifyLength
