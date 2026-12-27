import LargeBall

/-! Section 6. Apply `early_five` with the two-volume argument at each fixed
exponent and the first numerical instance of Corollary 5.2 at the upper end.
Each induction step intersects two eventual statements, so the local
threshold for n need not be uniform in a real interval. -/

noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.EarlyInduct

/-- The conclusion at the radius R_x, without any upper-volume assumption. -/
def AtScale (x : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (n : ℝ)^x ≤ volume S ((n : ℝ)^(2 + 2*x + 1/1000 : ℝ)) →
    diam S ≤ (n : ℝ)^5

/-- The next radius is exactly R_(x + 1/1000). -/
theorem previous (x : ℝ) (next : AtScale (x + 1/1000))
    (window : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n : ℝ)^x ≤ volume S ((n : ℝ)^(2 + 2*x + 1/1000 : ℝ)) →
      volume S ((n : ℝ)^(2 + 2*x + 3/1000 : ℝ)) ≤ (n : ℝ)^(x + 1/1000) →
      diam S ≤ (n : ℝ)^5) : AtScale x := by
  unfold AtScale at next ⊢
  filter_upwards [window, next] with n here later
  intro S gen low
  rcases le_total (volume S ((n : ℝ)^(2 + 2*x + 3/1000 : ℝ)))
      ((n : ℝ)^(x + 1/1000)) with small | big
  · exact here gen low small
  · apply later gen
    rw [show 2 + 2*(x + 1/1000) + 1/1000 = 2 + 2*x + 3/1000 by ring]
    exact big

/-- The 150 descents in Theorem 6.2, with the initial radius n^2.22. -/
theorem early_five
    (window : ∀ x : ℝ, 11/100 ≤ x → x ≤ 26/100 →
      ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
        Subgroup.closure (S : Set (A n)) = ⊤ →
        (n : ℝ)^x ≤ volume S ((n : ℝ)^(2 + 2*x + 1/1000 : ℝ)) →
        volume S ((n : ℝ)^(2 + 2*x + 3/1000 : ℝ)) ≤ (n : ℝ)^(x + 1/1000) →
        diam S ≤ (n : ℝ)^5)
    (upper : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n : ℝ)^(26/100 : ℝ) ≤ volume S ((n : ℝ)^3) →
      diam S ≤ (n : ℝ)^5) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n : ℝ)^(11/100 : ℝ) ≤ volume S ((n : ℝ)^(222/100 : ℝ)) →
      diam S ≤ (n : ℝ)^5 := by
  have descend : ∀ j : ℕ, j ≤ 150 → AtScale (26/100 - (j : ℝ)/1000) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_div, sub_zero]
      unfold AtScale
      filter_upwards [eventually_room, upper] with n hn large
      intro S gen low
      have cost := rpow_le_rpow_of_exponent_le hn.one.le
        (by norm_num : (2 : ℝ) + 2*(26/100) + 1/1000 ≤ 3)
      rw [rpow_ofNat] at cost
      exact large gen (low.trans (volume_le (ball_mono cost)))
    | succ j ih =>
      intro hj
      have bound : (j : ℝ) + 1 ≤ 150 := by exact_mod_cast hj
      rw [Nat.cast_succ]
      apply previous
      · rw [show 26/100 - ((j : ℝ) + 1)/1000 + 1/1000 = 26/100 - (j : ℝ)/1000 by ring]
        exact ih (by omega)
      · exact window _ (by linarith only [bound])
          (by linarith only [Nat.cast_nonneg (α := ℝ) j])
  have start : AtScale (11/100) := by
    convert descend 150 le_rfl using 1
    norm_num
  unfold AtScale at start
  filter_upwards [eventually_room, start] with n hn done
  intro S gen low
  apply done gen
  exact low.trans (volume_le (ball_mono (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))

end Diameter250.Faster.Independent.EarlyInduct
end
