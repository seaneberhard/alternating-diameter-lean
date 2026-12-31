import Subset.Step13

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/PowerRepeat.lean -/
/-! Repeating the specified law gives the tuple estimate for that same walk. -/
noncomputable section
open Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.PowerRepeat
open PowerBase RandomPrefix

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

/-- Squared contraction factors multiply under independent repetition.
No symmetry of the one-step law is required. -/
theorem repeat_damps {μ : Law G} {a : ℝ} (ha : 0 ≤ a)
    (h : (asMean μ).Damps X a) (j : ℕ) :
    (asMean (walk μ j)).Damps X (a^j) := by
  induction j with
  | zero =>
    intro f _
    rw [pow_zero, one_mul]
    exact (asMean (walk μ 0)).act_energy f
  | succ j ih =>
    intro f hf
    have step : (asMean (walk μ (j+1))).act f =
        (asMean (walk μ j)).act ((asMean μ).act f) := by
      funext x
      change (conv μ (walk μ j)).ex (fun g => f (g • x)) =
        (walk μ j).ex (fun g => μ.ex (fun b => f (b • g • x)))
      simp only [conv_ex, mul_smul]
      exact μ.ex_comm (walk μ j) (fun b g => f (b • g • x))
    rw [step, pow_succ, mul_assoc]
    exact (ih _ ((asMean μ).act_centered hf)).trans
      (mul_le_mul_of_nonneg_left (h f hf) (pow_nonneg ha j))

variable {n : ℕ}

/-- The relative error is at most n^(-10k) after the indicated number
of rounds, including the cardinality cost for pointwise comparison. -/
theorem repeat_mixes {μ : Law (A n)} {k j : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hδ : δ ≤ 1)
    (h : (asMean μ).Damps (Tuples n k) ((1-δ)^2))
    (budget : 11*(k:ℝ)*Real.log n ≤ j*δ) :
    (asMean (walk μ j)).Mixes (Tuples n k) (precision n k) := by
  have : Nonempty (Tuples n k) := ⟨Fin.castLEEmb hk⟩
  have hp : (0:ℝ) < Fintype.card (Tuples n k) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : (Fintype.card (Tuples n k):ℝ) ≤ (n:ℝ)^k := by
    rw [tuple_card]
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 ≤ 1-δ := sub_nonneg.mpr hδ
  have rate := EntryMix.rounds (k:=k+10*k) (m:=j) hn hδ
    (by push_cast; linarith only [budget])
  have d := repeat_damps (sq_nonneg _) h j
  refine d.mixes (by positivity) (by unfold precision; positivity) ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  apply pow_le_pow_left₀ (pow_nonneg hr j)
  rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
  apply (mul_le_mul hc rate (pow_nonneg hr j) (by positivity)).trans
  rw [precision, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end Diameter250.Faster.Independent.PowerRepeat
end
