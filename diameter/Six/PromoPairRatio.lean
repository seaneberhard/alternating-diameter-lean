import Six.PromoShift
import Six.CostTrainTail
import Six.MomentTraining

/-!
# Discarding oversized lists

Paper.tex 3030–3040. Compare the finite pair estimate with the pruning
threshold, including the case of no wide tests at the full shift interval.
The divisor estimate is supplied separately, uniformly for d ≤ n.
-/

namespace Six.PromoPairRatio

open Real Diameter250 MomentTraining
noncomputable section

variable {n d F t : ℕ} {α δ β : ℝ}

private lemma leading (hn : Room n)
    (hd : (d.divisors.card : ℝ) ≤ (n : ℝ) ^ (0.000001 : ℝ)) :
    3 * (1 + log (n : ℝ)) * d.divisors.card ≤
      (10 : ℝ) ^ (-42 : ℤ) * (n : ℝ) ^ (0.000005 : ℝ) := by
  have hl := hn.plus
  have h9 : (10 : ℝ)^60 ≤ log (n : ℝ)^9 :=
    hn.long.trans (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have h10 : 3 * (1 + log (n : ℝ)) ≤ (10 : ℝ) ^ (-42 : ℤ) * log (n : ℝ)^10 := by
    norm_num
    linarith only [hn.long, mul_le_mul_of_nonneg_right h9 hl.le]
  calc
    _ ≤ ((10 : ℝ)^(-42 : ℤ) * log (n : ℝ)^10) * (n : ℝ)^(0.000001 : ℝ) :=
      mul_le_mul h10 hd (Nat.cast_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hn.power (by norm_num)) (by positivity)

private lemma block_constant (hn : Room n) (ht : t ≤ 23) :
    (3 : ℝ) ^ (t + 1) ≤ (10 : ℝ)^(-42 : ℤ) * (n : ℝ)^(0.000005 : ℝ) := by
  have h : (10 : ℝ)^60 ≤ log (n : ℝ)^10 :=
    hn.long.trans (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  calc
    _ ≤ (3 : ℝ)^24 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ (10 : ℝ)^(-42 : ℤ) * (10 : ℝ)^60 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (h.trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))
      (by positivity)

/-- Rewriting the finite class size as a power does not introduce a
rounding allowance. -/
lemma exponent (hn : Room n) (hF : 1 ≤ F)
    (hmax : (F : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ)) :
    ∃ f : ℝ, f ≤ 0.524 ∧ (n : ℝ)^f = F := by
  have hf : 0 < (F : ℝ) := Nat.cast_pos.mpr hF
  refine ⟨log F / log n, ?_, ?_⟩
  · rw [div_le_iff₀ hn.plus, ← log_rpow hn.pos]
    exact log_le_log hf hmax
  · rw [rpow_def_of_pos hn.pos, mul_div_cancel₀ _ hn.plus.ne', exp_log hf]

/-- For a positive number of wide tests this uses the saving 0.00005 of
line 3037. The zero-test column has exactly the boundary contribution
3 F R², which the same estimate covers. -/
lemma boundary (hn : Room n) (hF : 1 ≤ F)
    (hmax : (F : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (hz : t = 0 → δ = 1) (hb : 0 < t → β = CostTrainTail.beta δ t) :
    (n : ℝ) * ((n : ℝ)^((t : ℝ)*β) * ((n : ℝ)^α)^2 *
        (3 * ((F : ℝ) / (n : ℝ)^δ))^(t + 1)) ≤
      3^(t + 1) * (F * (n : ℝ)^(2*α)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [hz rfl]
    have h := hn.pos
    simp only [Nat.cast_zero, zero_mul, rpow_zero, one_mul, rpow_one,
      Nat.zero_add, pow_one]
    rw [show 2 * α = α * (↑(2 : ℕ) : ℝ) by push_cast; ring, rpow_mul_natCast hn.pos.le]
    exact le_of_eq (by field_simp)
  · obtain ⟨f, hf, hpow⟩ := exponent hn hF hmax
    rw [← hpow, ← rpow_sub hn.pos]
    refine (PromoShift.false_power hn.one.le hf ht δ α β ?_).trans ?_
    · rw [hb ht, CostTrainTail.beta, ite_eq_right ht.ne']
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
          (by positivity)) (by positivity)


/-- The upper bound required by `PromoBudget.often` with true-hit
fraction 10⁻⁴⁰ and list-width exponent 2α + 0.000005. -/
theorem ratio (hn : Room n)
    (hd : (d.divisors.card : ℝ) ≤ (n : ℝ) ^ (0.000001 : ℝ))
    (hF : 1 ≤ F) (hmax : (F : ℝ) ≤ (n : ℝ) ^ (0.524 : ℝ))
    (ht : t ≤ 23) (hz : t = 0 → δ = 1)
    (hb : 0 < t → β = CostTrainTail.beta δ t) :
    let R := (n : ℝ)^α
    let K := (n : ℝ)^((t : ℝ)*β)
    let Δ := (F : ℝ)/(n : ℝ)^δ
    3 * R^2 * (F * (1 + Real.log n) * d.divisors.card) +
      (n : ℝ) * (K * R^2 * (3 * Δ)^(t + 1)) ≤
      (n : ℝ)^(2*α + 0.000005) * ((10 : ℝ)^(-40 : ℤ) * F - 10^4 / C₁ * F) := by
  dsimp only
  have hpow : ((n : ℝ)^α)^2 = (n : ℝ)^(2*α) := by
    rw [← rpow_mul_natCast hn.pos.le]
    push_cast
    rw [mul_comm α]
  let q := (F : ℝ) * (n : ℝ)^(2*α)
  have hq : 0 ≤ q := by unfold q; positivity
  have hc : (10 : ℝ)^(-42 : ℤ) + (10 : ℝ)^(-42 : ℤ) ≤
      (10 : ℝ)^(-40 : ℤ) - 10^4 / C₁ := by norm_num [C₁]
  calc
    _ ≤ 3 * ((n : ℝ)^α)^2 * (F * (1 + Real.log n) * d.divisors.card) +
        3^(t + 1) * q :=
      add_le_add (le_refl _) (boundary hn hF hmax hz hb)
    _ = (3 * (1 + log (n : ℝ)) * d.divisors.card + 3^(t + 1)) * q := by
      rw [hpow]
      unfold q
      ring
    _ ≤ ((10 : ℝ)^(-42 : ℤ) * (n : ℝ)^(0.000005 : ℝ) +
        (10 : ℝ)^(-42 : ℤ) * (n : ℝ)^(0.000005 : ℝ)) * q :=
      mul_le_mul_of_nonneg_right (add_le_add (leading hn hd) (block_constant hn ht)) hq
    _ ≤ ((10 : ℝ)^(-40 : ℤ) - 10^4 / C₁) * (n : ℝ)^(0.000005 : ℝ) * q := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hq
    _ = _ := by
      rw [rpow_add hn.pos]
      unfold q
      ring

end
end Six.PromoPairRatio

#print axioms Six.PromoPairRatio.ratio
