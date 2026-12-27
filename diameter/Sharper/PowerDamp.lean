import PowerMix
import PowerBridge
import PowerRepeat
import FlatBudget

/-! Use the same law and the specified power throughout. -/
noncomputable section
open Real Babai.Alt GroupDiameter
namespace Diameter250.Faster.Independent.PowerDamp
open PowerBase

variable {n k j : ℕ} {a δ : ℝ}

theorem mixes {ζ τ : Law (A n)}
    (hn : 1 ≤ n) (hk : k ≤ n) (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hδ : δ ≤ 1) (h : Gap (M ζ τ) (Tuples n k) δ)
    (budget : 11*(k:ℝ)*Real.log n ≤ j*δ) :
    (RandomPrefix.asMean (walk (M ζ τ) j)).Mixes (Tuples n k) (precision n k) :=
  PowerRepeat.repeat_mixes hn hk hδ
    (PowerBridge.damps (PowerMix.M_symm hζ hτ) (PowerMix.M_pos ζ τ) hδ h) budget

/-- The threshold estimate of ProfileFinish with lower endpoint .09. -/
theorem past (hn : Room n) (ha : 9/100 ≤ a) (ha' : a ≤ 1) :
    PastThreshold n ⌈(n:ℝ)^a⌉₊ ∧
      a * log (n:ℝ) ≤ log (⌈(n:ℝ)^a⌉₊:ℝ) := by
  let degree := fun (r : ℕ) (b : ℝ) => ⌈(r:ℝ)^b⌉₊
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have low : (n:ℝ)^a ≤ degree n a := Nat.le_ceil _
  have loglow : a * log (n:ℝ) ≤ log (degree n a:ℝ) := by
    rw [← log_rpow hn.pos]
    exact log_le_log (rpow_pos_of_pos hn.pos a) low
  refine ⟨⟨?_,?_,?_⟩, loglow⟩
  · have top := hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [ha] : 1/10^12 ≤ a)).trans low)
    have l := le_self_pow₀ L (by decide : (10:ℕ) ≠ 0)
    exact_mod_cast (show (2:ℝ) ≤ (degree n a:ℝ) by linarith only [hn.L,l,top])
  · apply Nat.ceil_le.mpr
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn.one.le ha'
  · have top := hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [ha] : 1/10^12 ≤ a)).trans low)
    have wide : (10:ℝ)^6 ≤ log (n:ℝ)^8 :=
      (show (10:ℝ)^6 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ L (by decide))
    have one : 1 ≤ log (degree n a:ℝ) := by
      linarith only [loglow, hn.L, mul_le_mul_of_nonneg_right ha hn.plus.le]
    apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg _) one)
    linarith only [top,mul_le_mul_of_nonneg_right wide (sq_nonneg (log (n:ℝ)))]


end Diameter250.Faster.Independent.PowerDamp
end
