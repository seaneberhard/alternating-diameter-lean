import ShortBridge
import Thin
import Raise
import OpenFlat

/-! Proposition 1.1. Every fixed positive list exponent and movement
fraction suffice. All constants are uniform over both laws. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.ShortLists
open PowerBase ShortTest

theorem detector (cfg : Settings) : Above cfg 2 := by
  obtain ⟨l, hl⟩ := exists_nat_gt (1/(cfg.power/2))
  let j := l+2
  have hj : 2 ≤ j := by unfold j; omega
  have more : 1 < (cfg.power/2) * (j:ℝ) := by
    rw [mul_comm]
    apply (div_lt_iff₀ (half_pos cfg.pos)).mp
    exact hl.trans_le (Nat.cast_le.mpr (show l ≤ j by unfold j; omega))
  apply ShortBridge.all hj
  · intro P _ _ _ C m hq hc hm hm1 B hb
    exact Thin.test (cfg:=cfg) hj more hq hc hm hm1 B hb
  · intro P _ _ _ C hq above hc M hm i hi
    exact Raise.tail hq above hc M hm i hi

theorem fixed (cfg : Settings) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      Inputs cfg b V → Gap (W₀ b V) (Tuples n k) δ := by
  rcases le_total 2 k with big | small
  · exact OpenFlat.of_above k big (detector cfg)
  refine ⟨1/8, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 100] with n hn
  intro b V h
  have hp : precision n 2 ≤ 1/2 := (precision_small hn (by decide : 1 ≤ 2)).trans (by norm_num)
  have hv := PowerBridge.gap_of_mixes_of_same (μ := V) (w := RandomPrefix.asMean V)
    (fun _ => rfl) (by norm_num : (0:ℝ) ≤ 1/2)
    ((marginal h.2.2 (by omega) small).weaken hp)
  intro f hf
  rw [PowerMix.D_W₀]
  linarith only [hv f hf, PowerBase.D_nonneg b f]

/-- The paper assumes the left side tends to zero. A bound of one
for each atom already suffices, uniformly in both laws. -/
theorem atom {n : ℕ} {α m : ℝ} (hn : Room n) (ha : 0 < α)
    (hm : (n:ℝ)^⌊(n:ℝ)^α⌋₊ * m ≤ 1) :
    m ≤ exp (-((n:ℝ)^α)/10) := by
  let d := ⌊(n:ℝ)^α⌋₊
  have large : 1 ≤ (d:ℝ) := by
    exact Nat.one_le_cast.mpr (Nat.le_floor (by simpa using (one_le_rpow hn.one.le ha.le : 1 ≤ (n:ℝ)^α)))
  have big : (n:ℝ)^α ≤ 2 * (d:ℝ) := by
    have h : (n:ℝ)^α < (d:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h,large]
  have p : 0 < (n:ℝ)^d := pow_pos hn.pos _
  have small : m ≤ 1/(n:ℝ)^d := (le_div_iff₀ p).mpr (by rw [mul_comm]; exact hm)
  apply small.trans
  rw [one_div, ← exp_log p, ← exp_neg, log_pow]
  apply exp_le_exp.mpr
  have l : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  linarith only [big,large,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg d)]

theorem proposition_1_1 (k : ℕ) {α ρ : ℝ} (ha : 0 < α) (hr : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ {b V : Law (A n)},
      (∀ g, (n:ℝ)^⌊(n:ℝ)^α⌋₊ * b.mass g ≤ 1) →
      (∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
        ρ * (n:ℝ) ≤ ((h⁻¹*g).val.support.card:ℝ)) →
      (RandomPrefix.asMean V).Mixes (Tuples n 2) (precision n 2) →
      Gap (W₀ b V) (Tuples n k) δ := by
  let cfg : Settings := ⟨α, min ρ 1, ha, lt_min hr zero_lt_one, min_le_right _ _⟩
  obtain ⟨δ,hd,hu,gap⟩ := fixed cfg k
  refine ⟨δ,hd,hu,?_⟩
  filter_upwards [eventually_room,gap] with n hn applyGap
  intro b V size move pair
  exact applyGap ⟨fun g => atom hn ha (size g), fun g hg h hh ne =>
    (mul_le_mul_of_nonneg_right (min_le_left ρ 1) (Nat.cast_nonneg n)).trans
      (move g hg h hh ne),pair⟩

end Diameter250.Faster.Independent.ShortLists
end
