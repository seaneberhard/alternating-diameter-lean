import OrderBarrier
import FlexibleTarget

/-! Small volume thresholds for intermediate diameter exponents. -/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.TargetTable
open WideRadius

theorem transport : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^(8583/1000:ℝ) < diam S →
    Babai.Reaches (ball S ((n:ℝ)^(161/100:ℝ))) (Tuples n 2) := by
  filter_upwards [eventually_room,UniversalStart.main,LowFixed.fixed_exit,
    SpeedCases.transport (by norm_num : (0:ℝ) ≤ 804/1000)] with n hn init fixer get
  intro S gen bad
  have hard : (n:ℝ)^5 < diam S := by
    rw [← Real.rpow_natCast]
    exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) bad
  have large := (le_self_pow₀ hn.one.le (by decide : (5:ℕ) ≠ 0)).trans_lt hard
  have sep : Tight S ((n:ℝ)^(185/100:ℝ)) := by
    by_contra h
    have out := fixer gen (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 185/100)) (init gen hard) h
    rw [← rpow_add hn.pos] at out
    exact bad.not_ge (out.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  have up : 2*(n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(185/100:ℝ) := by
    have two : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.size; omega)
    refine (mul_le_mul_of_nonneg_right two (rpow_pos_of_pos hn.pos _).le).trans ?_
    rw [mul_comm, ← rpow_add_one hn.pos.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  apply IntervalProfile.shorter hn (show 2*((804:ℝ)/1000)+2/1000 ≤ 161/100 by norm_num)
  exact get gen large fun g hg ne => (sep g (ball_mono up hg) ne).le

theorem profile {u v C : ℝ} (lo : 161/100 ≤ u) (top : u ≤ 2)
    (small : 1001/1000000 ≤ v) (hi : v ≤ 1) (cover : u+y ≤ v+2) (hC : 8583/1000 ≤ C)
    (pay : FlexibleTarget.Price u v C) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^v⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(u+y)) → diam S ≤ (n:ℝ)^C := by
  filter_upwards [eventually_room,transport,
    FlexibleTarget.volume_test (by linarith only [lo]) top small hi cover (by linarith only [hC]) pay] with n hn step finish
  intro S gen large
  by_contra! bad
  have hard := lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn.one.le hC) bad
  exact bad.not_ge (finish gen (IntervalProfile.shorter hn lo (step gen hard)) large)


theorem mid_price : FlexibleTarget.Price (161/100) (1132/1000000) (893925/100000) := by
  unfold FlexibleTarget.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(1132/1000000-1/10000000000))^9/(2^37*5^22))
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow, log_pow, log_pow] at h
  push_cast at h
  linarith only [h, Real.log_two_lt_d9, Real.log_five_lt_d9]

theorem mid : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(1132/1000000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16549/10000:ℝ)) →
    diam S ≤ (n:ℝ)^(893925/100000:ℝ) := by
  have h := profile le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num [y]) (by norm_num) mid_price
  rwa [show (161:ℝ)/100 + y = 16549/10000 by norm_num [y]] at h


theorem low_price : FlexibleTarget.Price (161/100) (1001/1000000) (906217/100000) := by
  unfold FlexibleTarget.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(1001/1000000-1/10000000000))^19/(2^187*5^1))
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow, log_pow, log_pow] at h
  push_cast at h
  linarith only [h, Real.log_two_lt_d9, Real.log_five_lt_d9]

theorem low : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(1001/1000000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16549/10000:ℝ)) →
    diam S ≤ (n:ℝ)^(906217/100000:ℝ) := by
  have h := profile le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num [y]) (by norm_num) low_price
  rwa [show (161:ℝ)/100 + y = 16549/10000 by norm_num [y]] at h


theorem high_price : FlexibleTarget.Price (161/100) (1200/1000000) (888095/100000) := by
  unfold FlexibleTarget.Price
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(1200/1000000-1/10000000000))^15/(2^120*5^11))
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow, log_pow, log_pow] at h
  push_cast at h
  linarith only [h, Real.log_two_lt_d9, Real.log_five_lt_d9]

theorem high : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (⌈(n:ℝ)^(1200/1000000:ℝ)⌉₊:ℝ)/10 ≤ volume S ((n:ℝ)^(16549/10000:ℝ)) →
    diam S ≤ (n:ℝ)^(888095/100000:ℝ) := by
  have h := profile le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num [y]) (by norm_num) high_price
  rwa [show (161:ℝ)/100 + y = 16549/10000 by norm_num [y]] at h


end Diameter250.Faster.Independent.TargetTable
end
