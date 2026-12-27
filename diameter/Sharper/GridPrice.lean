import OpenCore

/-!
In the repeated grid take q to be the number of input positions and D to
bound the squared entries. Use the first alternative of grid_price after
clipping and the second for at least four inputs. The sparse estimates
control the constant projection after joining two thresholded copies.
-/
noncomputable section
open Filter Real
open scoped Topology
namespace Diameter250.Faster.Independent.GridPrice
open Diameter250.Faster.Independent.Core

private lemma small (C : ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-a) ≤ ε := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have h' := h.const_mul C
  rw [mul_zero] at h'
  exact (h'.eventually (gt_mem_nhds hε)).mono fun _ hx => le_of_lt hx

private lemma diagonal {n l q r : ℕ} {A D C a b : ℝ}
    (hn : 1 ≤ (n : ℝ)) (ha : 0 < a) (hl : (n : ℝ)^a ≤ (l : ℝ))
    (hr : r ≤ q) (hA : 0 ≤ A) (hD : 0 ≤ D) (hd : D ≤ C * (n : ℝ)^(-b)) :
    16 * D * A * n / (l : ℝ)^q ≤
      (16 * C * A) * (n : ℝ)^(-(a * (r : ℝ) + b - 1)) := by
  have hp : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have he : ((n : ℝ)^a)^r ≤ (l : ℝ)^q :=
    (pow_le_pow_left₀ (rpow_pos_of_pos hp a).le hl r).trans
      (pow_le_pow_right₀ ((one_le_rpow hn ha.le).trans hl) hr)
  calc
    _ ≤ 16 * D * A * n / ((n : ℝ)^a)^r :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) he
    _ ≤ 16 * (C * (n : ℝ)^(-b)) * A * n / ((n : ℝ)^a)^r := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 16)) hA) hp.le)
        (by positivity)
    _ = 16 * C * A * ((n : ℝ)^(-b) * n / ((n : ℝ)^a)^r) := by ring
    _ = _ := by
      rw [← rpow_add_one hp.ne', ← rpow_mul_natCast hp.le, ← rpow_sub hp]
      ring_nf

variable {q : ℕ} {A η a b : ℝ}

/-- The variance estimate works for any grid exponent a with
    4a > 1 and any clipping exponent b with 2a + b > 1. -/
theorem grid_price_of_exponents (hq : 2 ≤ q) (hη : 0 < η) (hA : 1 ≤ A)
    (h4 : 1 < 4 * a) (h2 : 1 < 2 * a + b) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, (n : ℝ)^a ≤ (l : ℝ) →
      ∀ D : ℝ, 0 ≤ D → (D ≤ (n : ℝ)^(-b) ∨ (4 ≤ q ∧ D ≤ A)) →
        (q : ℝ) * (4 * A)^2 / l + 16 * D * A * n / (l : ℝ)^q ≤ η^2/16 := by
  have ha : 0 < a := by linarith only [h4]
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hε : 0 < η^2/32 := by positivity
  have e2 : 0 < a * ((2 : ℕ) : ℝ) + b - 1 := by
    push_cast
    linarith only [h2]
  have e4 : 0 < a * ((4 : ℕ) : ℝ) + 0 - 1 := by
    push_cast
    linarith only [h4]
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    small ((q : ℝ) * (4*A)^2) ha hε, small (16 * 1 * A) e2 hε,
    small (16 * A * A) e4 hε] with n hn h₁ h₂ h₄
  intro l hl D hD h
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have first : (q : ℝ) * (4 * A)^2 / l ≤ η^2/32 := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans
    rwa [rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv] at h₁
  have second : 16 * D * A * n / (l : ℝ)^q ≤ η^2/32 := by
    rcases h with h | ⟨hr,h⟩
    · exact (diagonal (b:=b) (C:=1) hn' ha hl hq hA' hD (by simpa using h)).trans h₂
    · exact (diagonal (b:=0) (C:=A) hn' ha hl hr hA' hD (by simpa using h)).trans h₄
  linarith only [first, second]

theorem grid_price (hq : 2 ≤ q) (hη : 0 < η) (hA : 1 ≤ A) :
    ∀ᶠ n : ℕ in atTop, let l := ⌈(n : ℝ)^(251/1000 : ℝ)⌉₊;
      ∀ D : ℝ, 0 ≤ D → (D ≤ (n : ℝ)^(-(499/1000 : ℝ)) ∨ (4 ≤ q ∧ D ≤ A)) →
        (q : ℝ) * (4 * A)^2 / l + 16 * D * A * n / (l : ℝ)^q ≤ η^2/16 := by
  filter_upwards [grid_price_of_exponents (a:=251/1000) (b:=499/1000)
    hq hη hA (by norm_num) (by norm_num)] with n h
  exact h _ (Nat.le_ceil _)

/-- A fixed multiplicative factor is harmless whenever 2b < 1. -/
theorem sparse_price_of_exponent (A C : ℝ) (hη : 0 < η) (hb : 2*b < 1) :
    ∀ᶠ n : ℕ in atTop, (A / (n : ℝ)^(-b))^2 / n * C ≤ η := by
  have h : 0 < 1 - b * ((2 : ℕ) : ℝ) := by
    push_cast
    linarith only [hb]
  filter_upwards [eventually_gt_atTop (0 : ℕ), small (A^2 * C) h hη] with n hn e
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ = A^2 * C * (((n : ℝ)^b)^2 / n) := by
      rw [rpow_neg hp.le, div_inv_eq_mul]
      ring
    _ = A^2 * C * (n : ℝ)^(-(1 - b * ((2 : ℕ) : ℝ))) := by
      rw [← rpow_mul_natCast hp.le, ← rpow_sub_one hp.ne', neg_sub]
    _ ≤ η := e

theorem sparse_price (A : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (A / (n : ℝ)^(-(499/1000 : ℝ)))^2 / n * A^2 ≤ η :=
  sparse_price_of_exponent A (A^2) hη (by norm_num)

theorem sparse_ratio (A : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (A / (n : ℝ)^(-(499/1000 : ℝ)))^2 / n ≤ η := by
  simpa only [mul_one] using sparse_price_of_exponent (b:=499/1000) A 1 hη (by norm_num)

end Diameter250.Faster.Independent.GridPrice
end
