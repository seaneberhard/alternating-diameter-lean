import LargeProfile
/-! Examples at larger radii, including the two thresholds for
the proposed exit from a word with many fixed letters. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.VolumeTable

lemma cost26050 : SpeedStart.Price (25601/10000) (1680/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(1680/10000-1/1000000))^2/2^5)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem test26050 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(1680/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(26050/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := LargeProfile.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) cost26050
  rwa [show (25601:ℝ)/10000 + WideRadius.y = 26050/10000 by norm_num [WideRadius.y]] at step


lemma cost20470 : SpeedStart.Price (20021/10000) (920/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(920/10000-1/1000000))^2/2^7)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem test20470 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(920/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(20470/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := LargeProfile.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) cost20470
  rwa [show (20021:ℝ)/10000 + WideRadius.y = 20470/10000 by norm_num [WideRadius.y]] at step


lemma cost22200 : SpeedStart.Price (21751/10000) (1090/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(1090/10000-1/1000000))^5/2^16)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem test22200 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(1090/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(22200/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := LargeProfile.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) cost22200
  rwa [show (21751:ℝ)/10000 + WideRadius.y = 22200/10000 by norm_num [WideRadius.y]] at step


lemma cost30000 : SpeedStart.Price (29551/10000) (2550/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(2550/10000-1/1000000))^1/2^2)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem test30000 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(2550/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(30000/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := LargeProfile.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) cost30000
  rwa [show (29551:ℝ)/10000 + WideRadius.y = 30000/10000 by norm_num [WideRadius.y]] at step


lemma cost35000 : SpeedStart.Price (34551/10000) (4660/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(4660/10000-1/1000000))^9/2^10)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem test35000 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(4660/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(35000/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := LargeProfile.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) cost35000
  rwa [show (34551:ℝ)/10000 + WideRadius.y = 35000/10000 by norm_num [WideRadius.y]] at step


end Diameter250.Faster.Independent.VolumeTable
end
