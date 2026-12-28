import Six.Reduction

/-!
The two tuple lengths in the volume exit of paper.tex 2106–2119, 2460,
3228 and 3270–3277. The smaller length is the one used in the trace test.
At the larger length the mass bound still absorbs the tuple count.
-/
namespace Six.RouteExitScale

open Real Diameter250 Babai.Alt GroupDiameter

variable {n : ℕ} {u : ℝ}

/-- The gap between the two lengths gives a power saving even after
rounding. Both choices are uniform over the final walk's certified rows. -/
theorem exists_scale_opening (hn : Room n) (hl : 0.0107 ≤ u) (hh : u ≤ 0.231)
    (m : ℝ) (hm : m * exp ((n:ℝ)^u) ≤ 1) (hm0 : 0 ≤ m) :
    ∃ (t b : ℕ) (η : ℝ), start n < t ∧ t < b ∧ 3*b ≤ n ∧
      (n:ℝ)^b * m ≤ 1/6 ∧ 20 ≤ ((start n:ℝ)-1)*η ∧ (t:ℝ)/b ≤ (n:ℝ)^(-η) ∧
      PastThreshold n t ∧ (u - 0.0000000002)*log (n:ℝ) ≤ log (t:ℝ) ∧
      (t:ℝ) ≤ (n:ℝ)^u := by
  let a := u - 0.0000000002
  let c := u - 0.00000000005
  let η : ℝ := 0.00000000002
  let t : ℕ := ⌈(n:ℝ)^a⌉₊
  let b : ℕ := ⌈(n:ℝ)^c⌉₊
  have ha : 1/10^12 ≤ a := by unfold a; linarith only [hl]
  have hc : 0 ≤ c := by unfold c; linarith only [hl]
  have hL : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have h10 : 4 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have h9 : 4 ≤ log (n:ℝ)^9 :=
      (show 4 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hL (by decide))
    rw [show (10:ℕ) = 9+1 from rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right h9 hn.plus.le
  have h6 : 6 ≤ log (n:ℝ)^10 := by linarith only [h10, hn.long]
  have hta : (n:ℝ)^a ≤ (t:ℝ) := Nat.le_ceil _
  have hbc : (n:ℝ)^c ≤ (b:ℝ) := Nat.le_ceil _
  have h1a : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le (by linarith only [ha])
  have h1c := one_le_rpow hn.one.le hc
  have ht : (t:ℝ) ≤ 2 * (n:ℝ)^a :=
    (Nat.ceil_lt_add_one (zero_le_one.trans h1a)).le.trans (by linarith only [h1a])
  have hb : (b:ℝ) ≤ 2 * (n:ℝ)^c :=
    (Nat.ceil_lt_add_one (zero_le_one.trans h1c)).le.trans (by linarith only [h1c])
  have hb0 : 0 < (b:ℝ) := (rpow_pos_of_pos hn.pos _).trans_le hbc
  have hmuch : log (n:ℝ)^10 ≤ (t:ℝ) :=
    hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le ha).trans hta)
  have hs : start n < t := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    exact hn.start_le.trans_lt ((pow_lt_pow_right₀ (by linarith only [hn.long])
      (by decide : (5:ℕ) < 10)).trans_le hmuch)
  have hra : (t:ℝ) ≤ (n:ℝ)^(-η+c) := by
    apply ht.trans
    exact (mul_le_mul_of_nonneg_right (by linarith only [h6] : 2 ≤ log (n:ℝ)^10)
      (zero_le_one.trans h1a)).trans (hn.power (by unfold a η c; linarith))
  have hr : (t:ℝ)/b ≤ (n:ℝ)^(-η) := by
    apply (div_le_iff₀ hb0).2
    rw [rpow_add hn.pos] at hra
    exact hra.trans (mul_le_mul_of_nonneg_left hbc (rpow_pos_of_pos hn.pos _).le)
  have htb : t < b := Nat.cast_lt (α := ℝ) |>.mp
    ((div_lt_one hb0).mp (hr.trans_lt (rpow_lt_one_of_one_lt_of_neg hn.one
      (by unfold η; norm_num))))
  have hb3 : 3*b ≤ n := by
    have bound := hn.power (x := c) (y := 1) (by unfold c; linarith only [hh])
    rw [rpow_one] at bound
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hb, bound, mul_le_mul_of_nonneg_right h6 (zero_le_one.trans h1c)]
  have hlog : a * log (n:ℝ) ≤ log (t:ℝ) := by
    rw [← log_rpow hn.pos]
    exact log_le_log (rpow_pos_of_pos hn.pos _) hta
  refine ⟨t, b, η, hs, htb, hb3, ?_, ?_, hr, ?_, hlog, ?_⟩
  · have twice : 2 * ((b:ℝ) * log (n:ℝ)) ≤ (n:ℝ)^u := by
      have h := hn.power (x := c) (y := u) (by unfold c; linarith)
      linarith only [h, mul_le_mul_of_nonneg_right hb hn.plus.le,
        mul_le_mul_of_nonneg_right h10 (zero_le_one.trans h1c)]
    have big : log (n:ℝ) ≤ (b:ℝ) * log (n:ℝ) :=
      le_mul_of_one_le_left hn.plus.le (h1c.trans hbc)
    have absorb : 6 * (n:ℝ)^b ≤ exp ((n:ℝ)^u) := by
      have np := hn.pos
      rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by norm_num)
        (by positivity), log_pow, log_exp]
      linarith only [twice, big, hn.long, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith only [mul_le_mul_of_nonneg_left absorb hm0, hm]
  · have hs2 := (le_self_pow₀ hL (by decide : (2:ℕ) ≠ 0)).trans (start_sq n)
    unfold η
    linarith only [hs2, hn.long]
  · have htlog : 1 ≤ log (t:ℝ) := by
      linarith only [hlog, hn.long, mul_le_mul_of_nonneg_right ha hn.plus.le]
    refine ⟨by have := hn.start_low; omega, by omega, ?_⟩
    apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg t) htlog)
    have hstart : (1000 * log (n:ℝ))^2 ≤ (start n:ℝ) := Nat.le_ceil _
    linarith only [hstart, Nat.cast_le (α := ℝ) |>.mpr hs.le]
  · exact hra.trans (rpow_le_rpow_of_exponent_le hn.one.le (by unfold η c; linarith))

/-- Specialization used in the later walk. -/
theorem exists_scale (hn : Room n) (hl : 0.06 ≤ u) (hh : u ≤ 0.231)
    (m : ℝ) (hm : m * exp ((n:ℝ)^u) ≤ 1) (hm0 : 0 ≤ m) :
    ∃ (t b : ℕ) (η : ℝ), start n < t ∧ t < b ∧ 3*b ≤ n ∧
      (n:ℝ)^b * m ≤ 1/6 ∧ 20 ≤ ((start n:ℝ)-1)*η ∧ (t:ℝ)/b ≤ (n:ℝ)^(-η) ∧
      PastThreshold n t ∧ (u - 0.0000000002)*log (n:ℝ) ≤ log (t:ℝ) ∧
      (t:ℝ) ≤ (n:ℝ)^u :=
  exists_scale_opening hn (by linarith only [hl]) hh m hm hm0

end Six.RouteExitScale
