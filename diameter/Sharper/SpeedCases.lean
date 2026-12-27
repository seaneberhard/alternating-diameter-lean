import AtTwo

/-! Pack ordered-pair images under a bound for the fixed letters of
very short words. Both numerical applications still assume that bound. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster.Independent.SpeedCases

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


def Separated {n : ℕ} (S : Finset (A n)) (β : ℝ) :=
  ∀ g ∈ ball S (2*(n:ℝ)^(1/1000:ℝ)), g ≠ 1 →
    ((fixed g).card:ℝ) ≤ (n:ℝ)^β

theorem transport {β : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ) < diam S →
    Separated S β → Reaches (ball S ((n:ℝ)^(2*β+2/1000))) (Tuples n 2) := by
  have supply := Faster.tiny_eventually
  unfold TinySupply at supply
  filter_upwards [eventually_room,supply] with n hn grow
  intro S gen large sep
  have size := pair_ball_count hn (grow gen large)
  have small : (n:ℝ)^(2-2*β) ≤ (n:ℝ)^3 := by
    rw [← rpow_ofNat (n:ℝ) 3]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hβ])
  refine SpeedProfile.reach (B:=ball S ((n:ℝ)^(1/1000:ℝ))) hn hβ gen
    ⟨1,one_ball _ _⟩ (Finset.Subset.refl _)
    (SpeedProfile.many hn (small.trans size) ?_)
  intro a ha b hb ne
  have h0 : 0 ≤ (n:ℝ)^(1/1000:ℝ) := by positivity
  apply sep _ _ (fun h => ne (inv_mul_eq_one.mp h).symm)
  rw [two_mul]
  exact mem_ball_mul h0 h0 (mem_ball_inv hb) ha

lemma cost8340 : SpeedStart.Price (16700/10000) (645/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(645/10000-1/1000000))/2^4)
  rw [log_div (by norm_num) (by norm_num),log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem test8340 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Separated S (8340/10000) →
    (⌈(n:ℝ)^(645/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(17149/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := SpeedBalls.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [WideRadius.y]) cost8340
  rw [show (16700:ℝ)/10000 + WideRadius.y = 17149/10000 by norm_num [WideRadius.y]] at step
  filter_upwards [eventually_room,transport (by norm_num : (0:ℝ) ≤ 8340/10000), step] with n hn get finish
  intro S gen sep big
  rcases le_or_gt (diam S) (n:ℝ) with done|large
  · exact done.trans (le_self_pow₀ hn.one.le (by decide))
  have pair := get gen large sep
  rw [show (2:ℝ)*(8340/10000)+2/1000 = 16700/10000 by norm_num] at pair
  exact finish gen pair big

lemma cost8185 : SpeedStart.Price (16390/10000) (624/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(624/10000-1/1000000))/2^4)
  rw [log_div (by norm_num) (by norm_num),log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem test8185 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Separated S (8185/10000) →
    (⌈(n:ℝ)^(624/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16839/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := SpeedBalls.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [WideRadius.y]) cost8185
  rw [show (16390:ℝ)/10000 + WideRadius.y = 16839/10000 by norm_num [WideRadius.y]] at step
  filter_upwards [eventually_room,transport (by norm_num : (0:ℝ) ≤ 8185/10000), step] with n hn get finish
  intro S gen sep big
  rcases le_or_gt (diam S) (n:ℝ) with done|large
  · exact done.trans (le_self_pow₀ hn.one.le (by decide))
  have pair := get gen large sep
  rw [show (2:ℝ)*(8185/10000)+2/1000 = 16390/10000 by norm_num] at pair
  exact finish gen pair big

end Diameter250.Faster.Independent.SpeedCases
end
