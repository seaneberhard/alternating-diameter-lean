import FineStart
import FinePowerBudget

/-! Apply the same two energy comparisons at degree exponent x − .000001. -/
noncomputable section
open Real Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.FinePower
open PowerBase PowerBudget

variable {n k K H : ℕ} {x c d : ℝ} {S : Finset (A n)} {ζ τ b : Law (A n)}

theorem start (hn : Room n) (lo : 8980/100000 ≤ x) (hi : x ≤ 11/100)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hK : 1 ≤ K) (hKH : K ≤ H) (hH : H = ⌈(n:ℝ)^(x + 1/100000)⌉₊)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (big : 8 / cp k (ck c) d ≤ log n)
    (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (sζ : ζ.support ⊆ ball S ((n:ℝ)^2)) (sτ : τ.support ⊆ ball S ((n:ℝ)^2))
    (hb : ∀ g, b.mass g ≤ 2 * (walk ζ K).mass g)
    (pair : Gap τ (Tuples n 2) (1/(128*(H:ℝ))))
    (first : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2) →
      Gap (W₀ b V) (Tuples n k) c)
    (second : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k) →
      Gap (W₁ b V) (Tuples n ⌈(n:ℝ)^(x-1/1000000)⌉₊) d) :
    FineStart.Start S := by
  let t := ⌈(n:ℝ)^(x-1/1000000)⌉₊
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have fix := PowerJoint.fixed hn hK hKH hc hζ hτ hb pair first
  have gap := PowerJoint.growing hn hk hkn hK hKH hc hc' hd hζ hτ hb fix second
  have hp := cp_pos hk (ck_pos hc) hd
  have le := fixed_le_one (hK.trans hKH) (one_le_pow₀ L (n := 2))
    (cp_le_one hk (ck_pos hc) (ck_le_one hc') hd')
  have damps := PowerBridge.damps (PowerMix.M_symm hζ hτ)
    (PowerMix.M_pos ζ τ) le gap
  obtain ⟨past, lower⟩ := FinePowerBudget.past (a := x-1/1000000) hn
    (by linarith only [lo]) (by linarith only [hi])
  have count := FinePowerBudget.steps (t := t) hn lo hH rfl hp big
  obtain ⟨ν, support, collision⟩ := PowerFinish.collision (hk.trans hkn) past.le le
    (PowerPrice.M_support sζ sτ) damps (PowerBudget.price hn (hK.trans hKH) t hp)
  exact ⟨t, _, x-1/1000000, 2*x+12/1000000, ν, past, by linarith only [lo],
    lower, by linarith only [lo], count, FinePowerBudget.finish lo hi, support, collision⟩

end Diameter250.Faster.Independent.FinePower
end
