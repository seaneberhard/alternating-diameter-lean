import SpeedBalls
/-! Selected costs in the pair transport test. The exponents in the
names give the pair radius. The volume test uses 0.0449 more. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.SpeedTable

lemma cost5000 : SpeedStart.Price (5000/10000) (197/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(197/10000-1/1000000))^3/2^17)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem pair5000 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Babai.Reaches (ball S ((n:ℝ)^(5000/10000:ℝ))) (Tuples n 2) →
    (⌈(n:ℝ)^(197/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(5449/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := SpeedBalls.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [WideRadius.y]) cost5000
  rwa [show (5000:ℝ)/10000 + WideRadius.y = 5449/10000 by norm_num [WideRadius.y]] at step

lemma cost10000 : SpeedStart.Price (10000/10000) (326/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(326/10000-1/1000000))^16/2^79)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem pair10000 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Babai.Reaches (ball S ((n:ℝ)^(10000/10000:ℝ))) (Tuples n 2) →
    (⌈(n:ℝ)^(326/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(10449/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := SpeedBalls.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [WideRadius.y]) cost10000
  rwa [show (10000:ℝ)/10000 + WideRadius.y = 10449/10000 by norm_num [WideRadius.y]] at step

lemma cost16100 : SpeedStart.Price (16100/10000) (606/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(606/10000-1/1000000))^22/2^89)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem pair16100 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Babai.Reaches (ball S ((n:ℝ)^(16100/10000:ℝ))) (Tuples n 2) →
    (⌈(n:ℝ)^(606/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16549/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := SpeedBalls.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [WideRadius.y]) cost16100
  rwa [show (16100:ℝ)/10000 + WideRadius.y = 16549/10000 by norm_num [WideRadius.y]] at step

lemma cost19551 : SpeedStart.Price (19551/10000) (866/10000) := by
  unfold SpeedStart.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(866/10000-1/1000000))^17/2^60)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem pair19551 : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    Babai.Reaches (ball S ((n:ℝ)^(19551/10000:ℝ))) (Tuples n 2) →
    (⌈(n:ℝ)^(866/10000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(20000/10000:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  have step := SpeedBalls.volume_test (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [WideRadius.y]) cost19551
  rwa [show (19551:ℝ)/10000 + WideRadius.y = 20000/10000 by norm_num [WideRadius.y]] at step

end Diameter250.Faster.Independent.SpeedTable
end
