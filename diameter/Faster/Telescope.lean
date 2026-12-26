import Improved.Seed

/-! Sum the stabiliser inequalities over 112 radii. Each application of
the centraliser inequality shifts the interval by seven and halves the
coefficient of the remaining sum. -/

noncomputable section
open Finset
namespace Diameter250.Faster

theorem telescope {E H C : ℕ → ℝ} {D A B O : ℝ}
    (init : E 0 ≤ H 5 + O) (finish : H 117 + O ≤ E 118)
    (hs : ∀ i, 5 ≤ i → i < 117 → H i + D ≤ H (i+1) + C i + A)
    (hc : ∀ i, 5 ≤ i → i < 166 → 2*C i ≤ C (i+7) + E (i+8) - E (i+7) + B)
    (direct : ∀ i, 5 ≤ i → i < 173 → C i ≤ E (i+4) - E i + B)
    (mono : Monotone E)
    (cost : ∀ i, 2 ≤ i → i ≤ 176 → E i ≤ (100229/100000:ℝ)^i * E 0)
    (nonneg : 0 ≤ E 0) (fee : A+B ≤ 26/1000000*E 0) :
    D ≤ 598/100000 * E 0 := by
  let Y (a : ℕ) := ∑ i ∈ range 112, (C (i+a) - B)
  have price (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 176) (d : ℝ) (hd : (100229/100000:ℝ)^i ≤ 1+d) :
      E i - E 0 ≤ d * E 0 := by
    linarith only [cost i lo hi, mul_le_mul_of_nonneg_right hd nonneg]
  have first : 112*(D-(A+B)) ≤ 310/1000 * E 0 + Y 5 := by
    let F (i : ℕ) := H (i+5)
    have s : ∀ i ∈ range 112, D-(A+B) ≤ F (i+1) - F i + (C (i+5)-B) := by
      intro i hi
      have h := mem_range.mp hi
      change D-(A+B) ≤ H (i+5+1) - H (i+5) + (C (i+5)-B)
      linarith only [hs (i+5) (by omega) (by omega)]
    have u := sum_le_sum s
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat, sum_add_distrib,
      sum_range_sub F] at u
    change 112*(D-(A+B)) ≤ H 117 - H 5 + Y 5 at u
    linarith only [u, init, finish, price 118 (by decide) (by decide) (310/1000) (by norm_num)]
  have shift (a : ℕ) (lo : 5 ≤ a) (hi : a ≤ 54) (d : ℝ)
      (hd : (100229/100000:ℝ)^(a+119) ≤ 1+d) :
      2*Y a ≤ Y (a+7) + d * E 0 := by
    let F (i : ℕ) := E (i+(a+7))
    have s : ∀ i ∈ range 112, 2*(C (i+a)-B) ≤
        (C (i+(a+7))-B) + (F (i+1) - F i) := by
      intro i hi'
      have h := mem_range.mp hi'
      unfold F
      rw [show i+1+(a+7) = i+a+8 by omega, show i+(a+7) = i+a+7 by omega]
      linarith only [hc (i+a) (by omega) (by omega)]
    have u := sum_le_sum s
    rw [← mul_sum, sum_add_distrib, sum_range_sub F] at u
    change 2*Y a ≤ Y (a+7) + (E (112+(a+7)) - E (0+(a+7))) at u
    rw [show 112+(a+7) = a+119 by omega] at u
    linarith only [u, mono (Nat.zero_le (0+(a+7))), price (a+119) (by omega) (by omega) d hd]
  have last : Y 61 ≤ 4*(496/1000 * E 0) := by
    let F (i : ℕ) := E (i+61) + E (i+62) + E (i+63) + E (i+64)
    have s : ∀ i ∈ range 112, C (i+61)-B ≤ F (i+1) - F i := by
      intro i hi
      have h := mem_range.mp hi
      change C (i+61)-B ≤ (E (i+62) + E (i+63) + E (i+64) + E (i+65)) -
        (E (i+61) + E (i+62) + E (i+63) + E (i+64))
      have v := direct (i+61) (by omega) (by omega)
      change C (i+61) ≤ E (i+65) - E (i+61) + B at v
      linarith only [v]
    have u := sum_le_sum s
    rw [sum_range_sub F] at u
    change Y 61 ≤ (E 173 + E 174 + E 175 + E 176) - (E 61 + E 62 + E 63 + E 64) at u
    linarith only [u, mono (show 173 ≤ 176 by decide), mono (show 174 ≤ 176 by decide),
      mono (show 175 ≤ 176 by decide), mono (Nat.zero_le 61), mono (Nat.zero_le 62),
      mono (Nat.zero_le 63), mono (Nat.zero_le 64), price 176 (by decide) (by decide) (496/1000) (by norm_num)]
  have s₁ := shift 5 (by decide) (by decide) (328/1000) (by norm_num)
  have s₂ := shift 12 (by decide) (by decide) (350/1000) (by norm_num)
  have s₃ := shift 19 (by decide) (by decide) (372/1000) (by norm_num)
  have s₄ := shift 26 (by decide) (by decide) (394/1000) (by norm_num)
  have s₅ := shift 33 (by decide) (by decide) (416/1000) (by norm_num)
  have s₆ := shift 40 (by decide) (by decide) (439/1000) (by norm_num)
  have s₇ := shift 47 (by decide) (by decide) (462/1000) (by norm_num)
  have s₈ := shift 54 (by decide) (by decide) (486/1000) (by norm_num)
  simp only [Nat.reduceAdd] at s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈
  linarith only [first, fee, nonneg, last, s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈]

end Diameter250.Faster
