import Six.BlockMix
import Six.BlockInitial

/-!
The law at the end of the power walk in paper.tex 3244–3308. Each starting
power d is even, so a single Gram construction gives the law at that power.
The tuple hypothesis yields the test needed by Six.OnAlt.small_return.
-/

namespace Six.BlockGram

open Real GroupDiameter Babai.Alt OnAlt BlockNext WalkCondition WalkOrbit
  WalkPotential TraceRegular PowerPrice

noncomputable section

variable {n t : ℕ}

/-- The finite past-threshold test, at the last tuple exponent 0.125. -/
theorem threshold (hn : 10 ^ 15 ≤ log (n : ℝ)) (ht : t ≤ n)
    (hx : (n : ℝ) ^ (0.125 : ℝ) ≤ t) :
    PastThreshold n t ∧ 0.125 * log (n : ℝ) ≤ log (t : ℝ) := by
  have hn' : (1 : ℝ) < n := (Real.log_pos_iff (Nat.cast_nonneg n)).mp (by linarith)
  have hn0 := zero_lt_one.trans hn'
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_rpow hn0] at hl
  let z := 0.125 * log (n : ℝ)
  have hz : 10 ^ 12 ≤ z := by unfold z; linarith
  have hz' : 0 < z := by linarith
  have hq : (z/2)^2 ≤ (t : ℝ) := by
    apply le_trans _ hx
    rw [Real.rpow_def_of_pos hn0, mul_comm (log (n : ℝ))]
    change (z/2)^2 ≤ Real.exp z
    calc
      _ ≤ Real.exp (z/2)^2 := pow_le_pow_left₀ (by positivity)
        (by linarith only [Real.add_one_le_exp (z/2)]) _
      _ = _ := by rw [pow_two, ← Real.exp_add, add_halves]
  refine ⟨⟨?_, ht, ?_⟩, hl⟩
  · have h2 : (2 : ℝ) ≤ t := (show (2 : ℝ) ≤ (z/2)^2 by nlinarith only [hz]).trans hq
    exact_mod_cast h2
  · apply le_trans _ (mul_le_mul hq hl hz'.le (Nat.cast_nonneg _))
    have he : log (n : ℝ) = 8 * z := by unfold z; ring
    change 10 ^ 6 * log (n : ℝ) ^ 2 ≤ (z / 2) ^ 2 * z
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg z), sq_nonneg z]

theorem law {i : Fin 4} {ν : A n → ℝ}
    (ht : t ≤ n) (hν : IsLaw ν)
    (htrace : fixedTrace (Tuple n t) (power (gram ν) (d i)) ≤ 3/2) :
    ∃ μ : Law (A n), μ.mass = power (gram ν) (d i) ∧
      Mixes (extend μ) t ∧ PositiveDefinite (extend μ) ∧ (K μ.mass).PosSemidef := by
  have hy := power_law (gram_law hν) (d i)
  let μ := Law.ofMass (power (gram ν) (d i)) hy.1 hy.2
  have hm : μ.mass = power (gram ν) (d i) := by
    funext g
    exact Law.mass_ofMass _ _ _ _
  have he : 2 * (d i / 2) = d i := by fin_cases i <;> decide
  refine ⟨μ, hm, BlockMix.of_gram ht (power_law (gram_law hν) (d i / 2)) ?_ ?_⟩
  · rw [hm, gram_power, he]
  · rw [hm]
    exact htrace

theorem terminal {i : Fin 4} {ν : A n → ℝ}
    (hn : 10 ^ 15 ≤ log (n : ℝ)) (ht : t ≤ n) (hx : (n : ℝ) ^ (0.125 : ℝ) ≤ t)
    (hν : IsLaw ν) (htrace : fixedTrace (Tuple n t) (power (gram ν) (d i)) ≤ 3/2) :
    ∃ μ : Law (A n), μ.mass = power (gram ν) (d i) ∧
      Test (extend μ) 0.125 0 ∧ (K μ.mass).PosSemidef := by
  obtain ⟨past, hlog⟩ := threshold hn ht hx
  obtain ⟨μ, hm, mix, pd, psd⟩ := law ht hν htrace
  refine ⟨μ, hm, ⟨pd, by norm_num, by norm_num, by norm_num,
    t, 1, past, ?_, ?_, ?_⟩, psd⟩
  · linarith only [hlog, hn]
  · rw [Nat.cast_one]
    exact Real.one_le_rpow ((Real.log_pos_iff (Nat.cast_nonneg n)).mp (by linarith only [hn])).le (by norm_num)
  · simpa only [pow_one] using mix

end
end Six.BlockGram
