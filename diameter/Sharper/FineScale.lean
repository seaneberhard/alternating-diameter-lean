import SmallerBalls

/-! Start only 90 steps earlier. The existing theorem supplies the last step. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.FineScale
open FlatScale

theorem descend (step : ∀ x : ℝ, 8980/100000 ≤ x → x ≤ 11/100 → FlatScale.Window x) :
    FlatScale.At (8980/100000) := by
  have aux : ∀ j : ℕ, j ≤ 90 → FlatScale.At (9070/100000 - (j:ℝ)/100000) := by
    intro j
    induction j with
    | zero => intro _; simpa using SmallerBalls.by_law
    | succ j ih =>
      intro hj
      have le : (j:ℝ)+1 ≤ 90 := by exact_mod_cast hj
      rw [Nat.cast_succ]
      let y : ℝ := 9070/100000 - ((j:ℝ)+1)/100000
      have next : FlatScale.At (y+1/100000) := by
        rw [show y + 1/100000 = 9070/100000 - (j:ℝ)/100000 by unfold y; ring]
        exact ih (by omega)
      have mid := step y (by unfold y; linarith only [le])
        (by unfold y; linarith only [Nat.cast_nonneg (α:=ℝ) j])
      unfold FlatScale.At at next ⊢
      unfold FlatScale.Window at mid
      filter_upwards [next,mid] with n later stop
      intro S gen flat
      by_cases h : Flat S (K n (y+1/100000))
      · exact later gen h
      · exact stop gen flat h
  convert aux 90 le_rfl using 1
  norm_num

theorem finish (step : ∀ x : ℝ, 8980/100000 ≤ x → x ≤ 11/100 → FlatScale.Window x) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
      Subgroup.closure (S : Set (A n)) = ⊤ →
      (n:ℝ)^(8980/100000:ℝ) ≤ volume S ((n:ℝ)^2) → diam S ≤ (n:ℝ)^5 := by
  have beginAt := descend step
  unfold FlatScale.At at beginAt
  filter_upwards [eventually_room,beginAt] with n hn run
  intro S gen big
  exact run gen (seed hn (by norm_num) big)


end Diameter250.Faster.Independent.FineScale
end
