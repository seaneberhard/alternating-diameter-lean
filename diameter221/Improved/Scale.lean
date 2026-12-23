import Improved.Transfer
import Reduction.Radii
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The tuple scale for the large-volume exit

We use a small, fixed amount of slack in the exponent. This avoids asymptotic
floor estimates and works for both the volume and the fixed-point exits.
-/
noncomputable section
open Real Filter GroupDiameter Vtlean.NonVN Babai.Alt

namespace Diameter250
variable {n t : ℕ} {a d : ℝ}

structure Room (n : ℕ) : Prop extends Large n where
  long : 10^60 ≤ Real.log (n:ℝ)

lemma eventually_log (X : ℝ) : ∀ᶠ n : ℕ in atTop, X ≤ log (n:ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop X)

lemma eventually_room : ∀ᶠ n : ℕ in atTop, Room n := by
  filter_upwards [eventually_log (10^60), eventually_ge_atTop (10000:ℕ)] with n h k
  exact ⟨⟨k, (by norm_num : (10:ℝ)^20 ≤ 10^60).trans h⟩, h⟩

lemma Room.logs (hn : Room n) : 10^18 * log (log (n:ℝ)) ≤ log (n:ℝ) := by
  have hs : 2*10^18 ≤ √(log (n:ℝ)) := Real.le_sqrt_of_sq_le (by linarith only [hn.long])
  have hl := Real.log_le_rpow_div hn.plus.le (show (0:ℝ) < 1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at hl
  have hw := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (log (n:ℝ)))
  rw [← sq, Real.sq_sqrt hn.plus.le] at hw
  linarith only [hl, hw]

lemma Room.spare (hn : Room n) : (log (n:ℝ))^10 ≤ (n:ℝ)^(1/10^12:ℝ) := by
  have l := hn.plus
  rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hn.pos _),
      log_pow, log_rpow hn.pos]
  push_cast
  linarith only [hn.logs,hn.ll]

lemma Room.power (hn : Room n) {x y : ℝ} (h : x + 1/10^12 ≤ y) :
    log (n:ℝ)^10 * (n:ℝ)^x ≤ (n:ℝ)^y := by
  apply (mul_le_mul_of_nonneg_right hn.spare (rpow_pos_of_pos hn.pos x).le).trans
  rw [← rpow_add hn.pos,add_comm]
  exact rpow_le_rpow_of_exponent_le hn.one.le h

lemma Room.ratio (hn : Room n) (ht : 1 ≤ t) :
    ((t:ℝ)/↑(2*t))^(start n-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have x : (t:ℝ)/↑(2*t) = (2:ℝ)⁻¹ := by push_cast; field_simp
  have hnpos := hn.pos
  rw [x, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
  have h := hn.plus
  have hs : 100*log (n:ℝ)+1 ≤ (start n:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    have s : (10000:ℝ) ≤ log (n:ℝ)^3 :=
      hn.L.trans (le_self_pow₀ (by linarith only [hn.L]) (by decide))
    linarith only [hn.L, mul_le_mul_of_nonneg_right s h.le]
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_pow, log_pow, Nat.cast_sub (by have := hn.start_low; omega)]
  push_cast
  linarith only [hs,mul_le_mul_of_nonneg_left half_le_log_two
    (show 0 ≤ (start n:ℝ) - 1 by linarith only [hs,h])]

/-- A tuple count that simultaneously has room for fixing and reaches the
collision-doubling threshold. -/
structure Scale (n t : ℕ) (a d : ℝ) : Prop where
  more : start n < t
  third : 3*t ≤ n
  slack : (↑(2*t) : ℝ) * log (n:ℝ) < (n:ℝ)^d
  lower : a * log (n:ℝ) ≤ log (t:ℝ)
  upper : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)
  threshold : PastThreshold n t

theorem exists_scale (hn : Room n) (ha : 1/10^11 ≤ a)
    (had : a + 2/10^12 ≤ d) (hd : d ≤ 1/1000) : ∃ t, Scale n t a d := by
  let t : ℕ := ⌈(n:ℝ)^a⌉₊
  have p := hn.pos
  have l := hn.plus
  have long := hn.L
  have hL : 1 ≤ log (n:ℝ) := by linarith only [long]
  have k : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le (by linarith only [ha])
  have low : (n:ℝ)^a ≤ t := Nat.le_ceil _
  have top : (t:ℝ) ≤ 2*(n:ℝ)^a :=
    (Nat.ceil_lt_add_one (zero_le_one.trans k)).le.trans (by linarith only [k])
  have envelope : 4 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have m : (10000:ℝ) ≤ log (n:ℝ)^9 := long.trans (le_self_pow₀ hL (by decide))
    linarith only [l, mul_le_mul_of_nonneg_right m l.le]
  have pol : log (n:ℝ)^10 ≤ (t:ℝ) :=
    hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [ha] : 1/10^12 ≤ a)).trans low)
  have more : start n < t := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact hn.start_le.trans_lt ((pow_lt_pow_right₀ (by linarith only [long])
      (by decide : (5:ℕ) < 10)).trans_le pol)
  have hlow : a*log (n:ℝ) ≤ log (t:ℝ) := by
    rw [← log_rpow p]
    exact log_le_log (rpow_pos_of_pos p a) low
  have tt : 1 ≤ log (t:ℝ) := by
    linarith only [hlow,hn.long,mul_le_mul_of_nonneg_right ha l.le]
  have bound : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := by
    apply top.trans
    exact (mul_le_mul_of_nonneg_right (by linarith only [envelope,long] : 2 ≤ log (n:ℝ)^10)
      (zero_le_one.trans k)).trans (hn.power (by linarith only [had,hd]))
  have third : 3*t ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have b := hn.power (by norm_num : (1:ℝ)/1000 + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    exact (mul_le_mul (by linarith only [envelope,long]) bound (by positivity)
      (by positivity : 0 ≤ log (n:ℝ)^10)).trans b
  refine ⟨t, more, third, ?_, hlow, bound, ?_⟩
  · push_cast
    have main := hn.power (x:=a) (y:=a+1/10^12) le_rfl
    apply lt_of_le_of_lt _ (rpow_lt_rpow_of_exponent_lt hn.one
      (by linarith only [had] : a+1/10^12 < d))
    linarith only [main,mul_le_mul_of_nonneg_right top l.le,
      mul_le_mul_of_nonneg_right envelope (zero_le_one.trans k)]
  have wide : (10:ℝ)^6 ≤ log (n:ℝ)^8 := by
    apply le_trans _ (le_self_pow₀ hL (by decide : (8:ℕ) ≠ 0))
    linarith only [hn.long]
  refine ⟨by have := hn.start_low; omega, by omega, ?_⟩
  apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg t) tt)
  linarith only [pol,mul_le_mul_of_nonneg_right wide (sq_nonneg (log (n:ℝ)))]

end Diameter250
