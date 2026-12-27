import SpeedBudget
import WideEnergy

/-! Cost of moving ordered pairs and the new volume bound. -/
noncomputable section
open Real Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.SpeedStart
open PowerBase PowerBudget WideSplit WideEnergy

def Price (u x : ℝ) : Prop :=
  2*u + (x+89812/1000000) + 20073/10000 * log (1/(x-1/1000000)) ≤ 89995/10000

variable {n k K H : ℕ} {x c d : ℝ} {S : Finset (A n)} {ζ τ b : Law (A n)}

theorem start (hn : Room n) {u : ℝ} (lo : 1/100 ≤ x) (hi : x ≤ 1)
    (top : u ≤ 2) (pay : Price u x)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hK : 1 ≤ K) (hKH : K ≤ H) (hH : H = ⌈(n:ℝ)^(8981/100000:ℝ)⌉₊)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (big : 8 / cp k (ck c) d ≤ log n)
    (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (sζ : ζ.support ⊆ ball S ((n:ℝ)^u)) (sτ : τ.support ⊆ ball S ((n:ℝ)^u))
    (hb : Controls b ζ (2*(K:ℝ)))
    (pair : Gap τ (Tuples n 2) (1/(128*(H:ℝ))))
    (first : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2) →
      Gap (W₀ b V) (Tuples n k) c)
    (second : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k) →
      Gap (W₁ b V) (Tuples n ⌈(n:ℝ)^(x-1/1000000)⌉₊) d) :
    StartFive S := by
  let t := ⌈(n:ℝ)^(x-1/1000000)⌉₊
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have fix := fixed hn hK hKH hc hζ hτ hb pair first
  have gap := growing hn hk hkn hK hKH hc hc' hd hζ hτ hb fix second
  have hp := cp_pos hk (ck_pos hc) hd
  have le := fixed_le_one (hK.trans hKH) (one_le_pow₀ L (n := 2))
    (cp_le_one hk (ck_pos hc) (ck_le_one hc') hd')
  have damps := PowerBridge.damps (PowerMix.M_symm hζ hτ)
    (PowerMix.M_pos ζ τ) le gap
  obtain ⟨past, lower⟩ := SpeedBudget.past (a := x-1/1000000) hn
    (by linarith only [lo]) (by linarith only [hi])
  have count := SpeedBudget.steps (t := t) hn lo hH rfl hp big
  obtain ⟨ν, support, collision⟩ := PowerFinish.collision (hk.trans hkn) past.le le
    (PowerPrice.M_support sζ sτ) damps (PowerBudget.price hn (hK.trans hKH) t hp)
  exact ⟨t, _, x-1/1000000, u, x+89812/1000000, ν, past, by linarith only [lo],
    lower, by linarith only [top], by linarith only [lo], count, pay, support, collision⟩


end Diameter250.Faster.Independent.SpeedStart
end
