import Six.BlockReady

/-! The fixed-letter test covers all powers, paper.tex 2766–2772, 2788–2792. -/

namespace Six.BlockSupport
open Real Babai.Alt Diameter250 BlockNext WalkCondition WalkOrbit WithLp

variable {n k : ℕ} {s : ℝ}

private theorem one (z : OnAlt.Vector n k) : TraceFinal.D z 1 = 0 := by
  rw [TraceFinal.D, map_one]
  change ‖toLp 2 z - toLp 2 z‖ = 0
  simp

private theorem sub (z : OnAlt.Vector n k) (g u : A n) :
    TraceFinal.D z (g⁻¹ * u) ≤ TraceFinal.D z g + TraceFinal.D z u :=
  (TraceFinal.D_mul z _ _).trans_eq (by rw [TraceFinal.D_inv])

private theorem large (hn : Room n) : (262144 : ℝ) ^ 2 ≤ (n : ℝ) ^ (0.002 : ℝ) := by
  rw [Real.rpow_def_of_pos hn.pos]
  linarith only [Real.add_one_le_exp (log (n : ℝ) * 0.002), hn.long]

theorem first (hn : Room n) (hs : 0 < s) (z : OnAlt.Vector n k)
    (W : Finset (A n)) (μ : A n → ℝ) (j : Fin 4) (m : ℕ) (hm : m ≤ M j) :
    LengthBound (TraceFinal.D z)
      (power (gram (initialLaw (TraceFinal.copies (A n) k) (toLp 2 z) W μ j s 262144)) m)
      (s * (n : ℝ) ^ (0.002 : ℝ)) := by
  apply LengthBound.mono _ (mul_le_mul_of_nonneg_left (large hn) hs.le)
  exact initial_support _ hs le_rfl (one z) (TraceFinal.D_mul z)
    (sub z) (fun _ => rfl) hm

theorem next (hn : Room n) (hs : 0 < s) (z : OnAlt.Vector n k)
    (W : Finset (A n)) (μ : A n → ℝ) (i j : Fin 4) (m : ℕ) (hm : m ≤ M j) :
    LengthBound (TraceFinal.D z)
      (power (gram (nextLaw (TraceFinal.copies (A n) k) (toLp 2 z) W μ i j s 262144)) m)
      (scale i j * s * (n : ℝ) ^ (0.002 : ℝ)) := by
  apply LengthBound.mono _ (mul_le_mul_of_nonneg_left (large hn) (mul_pos (scale_pos i j) hs).le)
  exact next_support _ hs le_rfl (one z) (TraceFinal.D_mul z)
    (sub z) (fun _ => rfl) hm

theorem dichotomy (z : OnAlt.Vector n k) (μ : A n → ℝ) (j : Fin 4) (ρ : ℝ)
    (hs : ∀ m ≤ M j, LengthBound (TraceFinal.D z)
      (power (gram μ) m) (s * (n : ℝ) ^ (0.002 : ℝ))) :
    (∃ g : A n, g ≠ 1 ∧ TraceFinal.D z g ≤ s * (n : ℝ) ^ (0.002 : ℝ) ∧
      (n : ℝ) ^ ρ ≤ (Finset.univ.filter (fun u : Fin n => g.val u = u)).card) ∨
    ∀ m ≤ M j, ∀ g : A n, g ≠ 1 → power (gram μ) m g ≠ 0 →
      ((Finset.univ.filter (fun u : Fin n => g.val u = u)).card : ℝ) < (n : ℝ) ^ ρ := by
  by_cases h : ∃ g : A n, g ≠ 1 ∧ TraceFinal.D z g ≤ s * (n : ℝ) ^ (0.002 : ℝ) ∧
      (n : ℝ) ^ ρ ≤ (Finset.univ.filter (fun u : Fin n => g.val u = u)).card
  · exact Or.inl h
  · exact Or.inr fun m hm g hg hp => lt_of_not_ge fun ge => h ⟨g, hg, hs m hm g hp, ge⟩

end Six.BlockSupport
