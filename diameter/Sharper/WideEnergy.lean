import WideSplit
import FinePower

/-! Use a common short law that bounds the Dirichlet form of b.
Only the two comparisons change from PowerJoint and FinePower. -/
noncomputable section
open Real Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.WideEnergy
open PowerBase PowerBudget PowerMix WideSplit

variable {n k K H t : ℕ} {x c d : ℝ} {S : Finset (A n)} {ζ τ b : Law (A n)}

theorem compare {X : Type} [Fintype X] [MulAction (A n) X]
    (hb : Controls b ζ (2*(K:ℝ))) (f : X → ℝ) :
    D b f ≤ 8*(K:ℝ)*D (M ζ τ) f := by
  rw [D_M]
  linarith only [hb f, mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (D_nonneg τ f)]

theorem fixed_cmp {X : Type} [Fintype X] [MulAction (A n) X]
    (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hb : Controls b ζ (2*(K:ℝ))) (T : ℕ) (f : X → ℝ) :
    D (W₀ b (walk (M ζ τ) T)) f ≤ (8 * (K:ℝ) + T) * D (M ζ τ) f / 4 := by
  rw [D_W₀]
  linarith only [compare (τ := τ) hb f,
    PowerWalk.D_walk_le _ (M_symm hζ hτ) T f]

theorem growing_cmp {X : Type} [Fintype X] [MulAction (A n) X]
    (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hb : Controls b ζ (2*(K:ℝ))) (T : ℕ) (f : X → ℝ) :
    D (W₁ b (walk (M ζ τ) T)) f ≤ (8 * (K:ℝ) + T) * D (M ζ τ) f := by
  rw [D_W₁]
  linarith only [PowerDom.D_conv_le b (walk (M ζ τ) T) f,
    compare (τ := τ) hb f, PowerWalk.D_walk_le _ (M_symm hζ hτ) T f]

theorem fixed (hn : Room n) (hK : 1 ≤ K) (hKH : K ≤ H) (hc : 0 < c)
    (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hb : Controls b ζ (2*(K:ℝ)))
    (pair : Gap τ (Tuples n 2) (1/(128*(H:ℝ))))
    (first : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2) →
      Gap (W₀ b V) (Tuples n k) c) :
    Gap (M ζ τ) (Tuples n k) (ck c / ((H:ℝ) * log n)) := by
  have H1 := hK.trans hKH
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have n2 : 2 ≤ n := by have := hn.size; omega
  have pay : 11 * ((2:ℕ):ℝ) * log n ≤
      (T₀ H (log n):ℝ) * (1 / (512 * (H:ℝ))) := by
    simpa only [Nat.cast_ofNat] using pair_mix H1 L
  have mix := PowerDamp.mixes (by omega) n2 hζ hτ (pair_le_one H1)
    (PowerPrice.pair_gap pair) pay
  intro f hf
  exact PowerBudget.fixed_gap hK hKH L hc (D_nonneg _ f)
    ((first _ mix f hf).trans (fixed_cmp hζ hτ hb _ f))

theorem growing (hn : Room n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hK : 1 ≤ K) (hKH : K ≤ H)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 0 < d)
    (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (hb : Controls b ζ (2*(K:ℝ)))
    (before : Gap (M ζ τ) (Tuples n k) (ck c / ((H:ℝ) * log n)))
    (second : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k) →
      Gap (W₁ b V) (Tuples n t) d) :
    Gap (M ζ τ) (Tuples n t) (cp k (ck c) d / ((H:ℝ) * log n ^ 2)) := by
  have H1 := hK.trans hKH
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have a := ck_pos hc
  have a' := ck_le_one hc'
  have mix := PowerDamp.mixes (hk.trans hkn) hkn hζ hτ
    (fixed_le_one H1 L a') before (fixed_mix H1 L k a a')
  intro f hf
  exact PowerBudget.growing_gap hK hKH L hk a a' hd (D_nonneg _ f)
    ((second _ mix f hf).trans (growing_cmp hζ hτ hb _ f))

theorem start (hn : Room n) (lo : 8980/100000 ≤ x) (hi : x ≤ 11/100)
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hK : 1 ≤ K) (hKH : K ≤ H) (hH : H = ⌈(n:ℝ)^(x + 1/100000)⌉₊)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 0 < d) (hd' : d ≤ 1)
    (big : 8 / cp k (ck c) d ≤ log n)
    (hζ : PowerBase.Symm ζ) (hτ : PowerBase.Symm τ)
    (sζ : ζ.support ⊆ ball S ((n:ℝ)^2)) (sτ : τ.support ⊆ ball S ((n:ℝ)^2))
    (hb : Controls b ζ (2*(K:ℝ)))
    (pair : Gap τ (Tuples n 2) (1/(128*(H:ℝ))))
    (first : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2) →
      Gap (W₀ b V) (Tuples n k) c)
    (second : ∀ V : Law (A n), (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k) →
      Gap (W₁ b V) (Tuples n ⌈(n:ℝ)^(x-1/1000000)⌉₊) d) :
    FineStart.Start S := by
  let t := ⌈(n:ℝ)^(x-1/1000000)⌉₊
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have fix := fixed hn hK hKH hc hζ hτ hb pair first
  have gap := growing hn hk hkn hK hKH hc hc' hd hζ hτ hb fix second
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

end Diameter250.Faster.Independent.WideEnergy
end
