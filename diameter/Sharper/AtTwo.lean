import SpeedProfile
import WideBalls

/-! Either the earlier volume is small or some very short word has
many fixed letters. This test needs separation only for quotients of
words used by the packing argument. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster.Independent.AtTwo

private lemma pair_ball_count {n : ℕ} {S : Finset (A n)} {r : ℝ}
    (hn : Room n) (rich : Later.Rich S r) :
    (n:ℝ)^3 ≤ ((ball S r).card:ℝ) := by
  rw [← Real.log_le_log_iff (pow_pos hn.pos _) (Vtlean.NonVN.card_pos S r),
    Real.log_pow, Nat.cast_ofNat]
  have h : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  refine le_trans ?_ rich
  calc
    _ ≤ log (n:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hn.L]) hn.plus.le
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)


theorem five : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (∀ g ∈ ball S (2*(n:ℝ)^(1/1000:ℝ)), g ≠ 1 →
      ((fixed g).card:ℝ) ≤ (n:ℝ)^(97655/100000:ℝ)) →
    (⌈(n:ℝ)^(866/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(20000/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have supply := Faster.tiny_eventually
  unfold TinySupply at supply
  filter_upwards [eventually_room,SpeedProfile.five,supply] with n hn finish grow
  intro S gen sep big
  rcases le_or_gt (diam S) (n:ℝ) with done|large
  · exact done.trans (le_self_pow₀ hn.one.le (by decide))
  have size := pair_ball_count hn (grow gen large)
  have small : (n:ℝ)^(469/10000:ℝ) ≤ (n:ℝ)^3 := by
    rw [← rpow_ofNat (n:ℝ) 3]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  refine finish (B:=ball S ((n:ℝ)^(1/1000:ℝ))) gen ⟨1,one_ball _ _⟩
    (Finset.Subset.refl _) (SpeedProfile.many hn (by rw [show (2:ℝ)-2*(97655/100000) = 469/10000 by norm_num]; exact small.trans size) ?_) big
  intro a ha b hb ne
  have h0 : 0 ≤ (n:ℝ)^(1/1000:ℝ) := by positivity
  apply sep _ _ (fun h => ne (inv_mul_eq_one.mp h).symm)
  rw [two_mul]
  exact mem_ball_mul h0 h0 (mem_ball_inv hb) ha

theorem remaining : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    volume S ((n:ℝ)^(20449/10000:ℝ)) < (⌈(n:ℝ)^(898/10000:ℝ)⌉₊:ℝ)/10 ∧
    (volume S ((n:ℝ)^(20000/10000:ℝ)) < (⌈(n:ℝ)^(866/10000:ℝ)⌉₊:ℝ)/10 ∨
      ∃ g ∈ ball S (2*(n:ℝ)^(1/1000:ℝ)), g ≠ 1 ∧
        (n:ℝ)^(97655/100000:ℝ) < ((fixed g).card:ℝ)) := by
  filter_upwards [five, WideBalls.volume_test] with n early wide
  intro S gen d
  constructor
  · rw [show (898:ℝ)/10000 = WideRadius.x by norm_num [WideRadius.x]]
    exact lt_of_not_ge (fun h => d.not_ge (wide gen h))
  by_cases h : volume S ((n:ℝ)^(20000/10000:ℝ)) < (⌈(n:ℝ)^(866/10000:ℝ)⌉₊:ℝ)/10
  · exact Or.inl h
  right
  by_contra no
  push Not at no
  exact d.not_ge (early gen no (le_of_not_gt h))

end Diameter250.Faster.Independent.AtTwo
end
