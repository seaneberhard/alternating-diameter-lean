import WeightedRows
import WeightedStep
import WeightedWalk
import WeightedForward
import WeightedMove

/-!
The growing-degree step of §3 of Smaller balls. The atom bound is used
only for the probability of resampling the original word. The same
weighted walk W₁ acts at every level. The comparison with the short
walk can therefore be made after this induction.
-/
noncomputable section
open Real Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.WeightedGap
open PowerBase

variable {n k t u : ℕ} {B : Finset (A n)} {μ : Babai.Law B}
  {b V : Law (A n)} {m η : ℝ}


theorem gap_power {a : ℝ} (hn : 100 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n)
    (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (low : a+4 ≤ 9*(k:ℝ)) (price : 2*(a+5) ≤ ((k:ℝ)-1)*η)
    (cost : 8*((t:ℝ)-k)*(84*(n:ℝ)^(3-a)) ≤ 1)
    (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : μ.Mixes (Tuples n k) (precision n k)) :
    Gap (W₁ b (JointWords.words μ)) (Tuples n t) (1/896) := by
  have product : WeightedBase.forward b μ = conv b (JointWords.words μ) :=
    WeightedForward.forward_eq b μ
  rw [W₁, ← product]
  obtain ⟨w,v,same,rev,dom,wait,movingPart⟩ := WeightedWalk.build (WeightedBase.forward b μ)
  obtain ⟨gap,best⟩ := Opening.spectrum same rev
  have first : 1/8 ≤ gap k := by
    have ep : precision n k ≤ 3/4 :=
      (precision_small (by omega) (by omega)).trans (by norm_num)
    rw [show (1/8:ℝ) = (1-3/4)/2 by norm_num]
    exact OpenGap.le_gap
      (OpenGap.opening_of_damps (by norm_num : (0:ℝ) ≤ 3/4) (mix.weaken ep).damps
        (WeightedForward.forward_ex b μ) wait movingPart) (best k (by omega) (by omega)).2
  have rows (p : ℕ) (kp : k ≤ p) (pt : p < t) (hd : 0 ≤ gap p) :
      min (1/448) ((1-4*(84*(n:ℝ)^(3-a)))*gap p) ≤ gap (p+1) := by
    have rat : (p:ℝ)/u ≤ (n:ℝ)^(-η) :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr pt.le) (Nat.cast_nonneg u)).trans ratio
    exact WeightedStep.step_power (by omega) third matching bound moving hk kn mix (by omega)
      (pt.trans tu) low price rat hd (WeightedRows.make_rows same rev dom (by omega) (by omega)
        (best p (by omega) (by omega)) (best (p+1) (by omega) (by omega)))
  have chain := GapChain.uniform_budget (by norm_num : (0:ℝ) ≤ 1/448)
    (by norm_num : (0:ℝ) ≤ 1/8) kt.le first (by positivity) cost rows
  have lower : 1/896 ≤ gap t :=
    (show (1:ℝ)/896 ≤ min (1/8) (1/448)/2 by norm_num).trans chain
  intro f hf
  exact (mul_le_mul_of_nonneg_right lower (Babai.energy_nonneg f)).trans
    (WeightedWalk.gap same (best t (by omega) (by omega)) f hf)

/-- At a = 5 the exceptional proportion is at most 84/n².
This is enough for all t ≤ n as soon as n ≥ 672. -/
theorem gap (hn : 672 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n) (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (price : 20 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : μ.Mixes (Tuples n k) (precision n k)) :
    Gap (W₁ b (JointWords.words μ)) (Tuples n t) (1/896) := by
  have two : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  refine gap_power (a:=5) (by omega) hk kn kt tu third matching bound moving
    (by linarith only [two]) (by linarith only [price]) ?_ ratio mix
  have big : 672 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith only [big]
  have upper : (t:ℝ)-k ≤ (n:ℝ) :=
    (sub_le_self _ (Nat.cast_nonneg k)).trans (Nat.cast_le.mpr (by omega))
  rw [show (3:ℝ)-5 = -2 by norm_num, rpow_neg pos.le, rpow_ofNat, ← div_eq_mul_inv,
    ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [upper, mul_le_mul_of_nonneg_right big pos.le]

/-- The same statement with both factors given directly as finite laws. -/
theorem gap_law (hn : 672 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n) (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (price : 20 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k)) :
    Gap (W₁ b V) (Tuples n t) (1/896) := by
  have eq : JointWords.words (RandomPrefix.asMean V) = V :=
    Law.ext' fun f => JointWords.words_ex (RandomPrefix.asMean V) f
  have h := gap hn hk kn kt tu third matching bound moving price ratio mix
  rwa [eq] at h

/-- The identical walk works at every smaller degree, including the opening block. -/
theorem through (hn : 672 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (price : 20 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k)) :
    ∀ j ≤ t, Gap (W₁ b V) (Tuples n j) (1/896) := by
  intro j hj
  rcases le_or_gt j k with small | large
  · obtain ⟨w,v,same,_,_,wait,move⟩ := WeightedWalk.build (conv b V)
    have ep : precision n k ≤ 3/4 :=
      (precision_small (by omega) (by omega)).trans (by norm_num)
    have ex : ∀ f, (conv b V).ex f = b.ex
        (fun g => (RandomPrefix.asMean V).mean fun h => f (g*h)) := conv_ex b V
    intro f hf
    have r := OpenGap.opening_of_damps (by norm_num : (0:ℝ) ≤ 3/4)
      ((marginal mix kn small).weaken ep).damps ex wait move f hf
    rw [BuildWalk.pairing_as_ex same] at r
    rw [D, W₁]
    linarith only [r, Babai.energy_nonneg f]
  · exact gap_law hn hk kn large (hj.trans_lt tu) third matching bound moving price
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg u)).trans ratio) mix

end Diameter250.Faster.Independent.WeightedGap
end
